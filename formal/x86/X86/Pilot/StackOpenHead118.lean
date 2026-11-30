module

public import X86.Pilot.StackOpenHead118Kit

/-!
# `stack_open::open`'s head: the claims' ranges (`h118c`, `h118o`)

Walks `StackOpenWalksI.wQc` (a point claim, through the block's slot) and `wQo` (the OOD claim, its slot pointing at
frame 1056): no memory written; `offset + 2 ^ len ≤ 2 ^ log_n` by `Pre.ck.cl` (the length's byte below 31).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A point claim.** -/
theorem h118c {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ t st, At118 C K k m t st → t < clN m → Eventually stepX (At118 C K k m (t + 1)) st := by
  intro m hpre t st a ht
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hb := fx.cb.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have eS : (at' (reg st.data .rax) (8 * t)).toNat = (reg st.data .rax).toNat + 8 * t :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw (Kept.refl _) (b := at' (reg st.data .rax) (8 * t)) (n := 8)
    (by omega) (by omega)
  have hsl : ∀ q, InRange (at' (reg st.data .rax) (8 * t)) 8 q →
      InRange (reg st.data .rax) ((clN m + 1) * 8) q := fun q h => inR_shift (o := 8 * t) h (by omega)
  have oC : RO K m (clP m) (32 * clN m) := hpre.ro .claims trivial
  obtain ⟨cM, cN, cS, -, -⟩ := oC
  have cN' := cN
  unfold NoWrap at cN'
  have eC : (at' (clP m) (32 * t)).toNat = (clP m).toNat + 32 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨tM, tN⟩ := part_ok cM cN hk (b := at' (clP m) (32 * t)) (n := 32) (by omega) (by omega)
  obtain ⟨tM0, -⟩ := part_ok cM cN (Kept.refl _) (b := at' (clP m) (32 * t)) (n := 32) (by omega) (by omega)
  have hcin : ∀ q, InRange (at' (clP m) (32 * t)) 32 q → InRange (clP m) (32 * clN m) q :=
    fun q h => inR_shift (o := 32 * t) h (by omega)
  have hSn := stack_nw' hpre
  have aG1 := apart_G hpre (a := at' (reg st.data .rax) (8 * t)) (n := 8) (by decide) fun q h hs =>
    blk_stk hpre hb (hsl q h) (inStk_of hpre hs)
  have aG2 := apart_G hpre (a := at' (clP m) (32 * t)) (n := 32) (by decide) fun q h =>
    notIn_of_apart cS cN hSn (hcin q h)
  have a12 := apart_blk hb (by decide) (by decide) hsl tM0
  unfold Apart at aG1 aG2 a12
  let E := Env.ofMachine st.data [(G m, 5456), (at' (reg st.data .rax) (8 * t), 8), (at' (clP m) (32 * t), 32)]
    (fun _ => 0) (Host.addrOf (k + 142)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩, ⟨tM, tN⟩] [hG, h0, h8, eS, hbn, hcl, ht, eC, cN', aG1, aG2, a12]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (8 * t) := a.rsi
  have hm : Match E SA118c st.data := by
    match_with using [SA118c] [hrsp, hrsi] [hG, hal, h0, h8, hGa, eS, hbn, hcl, ht, eC, cN']
    rw [show E.base 2 = at' (clP m) (32 * t) from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    show E.load 1 0 8 = _
    rw [load_eq rfl sM (by decide), BitVec.add_zero]
    exact fx.cb.el t ht
  -- the claim's words
  have cw : ∀ o, o + 8 ≤ 32 → word st.data.dmem (at' (clP m) (32 * t) + BitVec.ofNat 64 o) =
      word m.dmem (at' (clP m) (32 * t) + BitVec.ofNat 64 o) := fun o ho => by
    have e3 : at' (clP m) (32 * t) + BitVec.ofNat 64 o = clP m + BitVec.ofNat 64 (32 * t + o) := by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e3]
    exact ro_word hpre fx.bd (o := .claims) trivial trivial (off := 32 * t + o)
      (by show 32 * t + o + 8 ≤ 32 * clN m; omega)
  have hcl' := cl_le hpre (a := at' (clP m) (32 * t))
    (List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))
  have hlog := hpre.sh
  have hl30 := len_le hcl' (by omega)
  have L16 : E.load 2 16 1 = BitVec.ofNat 64 (word m.dmem (at' (clP m) (32 * t) + BitVec.ofNat 64 16)).toNat := by
    have e16 : (at' (clP m) (32 * t) + BitVec.ofNat 64 16).toNat = (at' (clP m) (32 * t)).toNat + 16 :=
      toNat_add_ofNat _ _ (by omega)
    obtain ⟨m16, -⟩ := part_ok tM tN (Kept.refl _) (b := at' (clP m) (32 * t) + BitVec.ofNat 64 16) (n := 8)
      (by omega) (by omega)
    rw [load_eqN rfl tM (by decide)]
    refine wordN1_eq m16 (by omega) ?_
    rw [cw 16 (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have L24 : E.load 2 24 8 = word m.dmem (at' (clP m) (32 * t) + BitVec.ofNat 64 24) := by
    rw [load_eq rfl tM (by decide)]
    exact cw 24 (by decide)
  have hr9 : E.regs .r9 = 1#64 := a.r9
  have hrcx : (E.regs .rcx).toNat = 2 ^ logN m := by
    show (reg st.data .rcx).toNat = _
    rw [a.rcx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hlog.2.2.2) (by decide))
  have hrsi' : (E.regs .rsi).toNat = 8 * t := by
    show (reg st.data .rsi).toNat = _
    rw [a.rsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrdx : (E.regs .rdx).toNat = 8 * (clN m + 1) := by
    show (reg st.data .rdx).toNat = _
    rw [a.rdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrng := rng_eval (E.regs .r8) (word m.dmem (at' (clP m) (32 * t) + BitVec.ofNat 64 24)) hcl'
    (by omega)
  walk_keep hp wQc hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso; rw [hrdx, hrsi'] at hc1; omega
  · exfalso; rw [hrdx, hrsi'] at hc1; omega
  · exfalso
    rw [L16, L24, hr9, hrng, hrcx] at hc1
    omega
  ok_split wQc_ok with kp0 si0 sp0 mm0 rg0
  have hww : writesWithin wQc.S2 [] = true := by simp only [writesWithin, mm0, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]
    exact (eval_ptr rfl 32).trans hrsp.symm
  have hc := a.cont
  rw [← hd] at hc
  refine .done _ ⟨hpc1, fx.move hd hsp hm1.df fun r hr => ?_, by omega, ?_, ?_, ?_, ?_, hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm1 kp0 (by simp)
  · refine (reg_of hm1 si0).trans ?_
    simp only [Sym.eval]
    rw [show E.regs .rsi = BitVec.ofNat 64 (8 * t) from a.rsi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      addN]
    congr 1
    omega
  · exact (reg_all hm1 kp0 (q := .rdx) (by simp)).trans a.rdx
  · exact (reg_all hm1 kp0 (q := .rcx) (by simp)).trans a.rcx
  · exact (reg_all hm1 kp0 (q := .r9) (by simp)).trans a.r9

/-- **The OOD claim**, its slot pointing at frame 1056. -/
theorem h118o {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ st, At118 C K k m (clN m) st → Eventually stepX (At118 C K k m (clN m + 1)) st := by
  intro m hpre st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hb := fx.cb.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have eS : (at' (reg st.data .rax) (8 * clN m)).toNat = (reg st.data .rax).toNat + 8 * clN m :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw (Kept.refl _) (b := at' (reg st.data .rax) (8 * clN m)) (n := 8)
    (by omega) (by omega)
  have hsl : ∀ q, InRange (at' (reg st.data .rax) (8 * clN m)) 8 q →
      InRange (reg st.data .rax) ((clN m + 1) * 8) q := fun q h => inR_shift (o := 8 * clN m) h (by omega)
  have aG1 := apart_G hpre (a := at' (reg st.data .rax) (8 * clN m)) (n := 8) (by decide) fun q h hs =>
    blk_stk hpre hb (hsl q h) (inStk_of hpre hs)
  unfold Apart at aG1
  let E := Env.ofMachine st.data [(G m, 5456), (at' (reg st.data .rax) (8 * clN m), 8)]
    (fun _ => 0) (Host.addrOf (k + 142)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩] [hG, h0, h8, eS, hbn, hcl, aG1]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (8 * clN m) := a.rsi
  have hm : Match E SA118o st.data := by
    match_with using [SA118o] [hrsp, hrsi] [hG, hal, h0, h8, hGa, eS, hbn, hcl]
    rw [show E.base 0 = G m from Env.base_eq rfl, show BitVec.ofInt 64 1088 = BitVec.ofNat 64 1088 from rfl]
    show E.load 1 0 8 = _
    rw [load_eq rfl sM (by decide), BitVec.add_zero, fx.ood, aG hpre]
  have hw0 : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (gM.of_kept hk) ho
  have w1072 : word st.data.dmem (G m + BitVec.ofNat 64 1104) = word m.dmem (at' (comP m) 80) := by
    have := fx.ws (1072, word m.dmem (at' (comP m) 80)) (by simp [headWs])
    dsimp only at this
    rw [show B m + BitVec.ofNat 64 1072 = G m + BitVec.ofNat 64 1104 from aG hpre 1072] at this
    exact this
  have w1080 : word st.data.dmem (G m + BitVec.ofNat 64 1112) = word m.dmem (at' (comP m) 88) := by
    have := fx.ws (1080, word m.dmem (at' (comP m) 88)) (by simp [headWs])
    dsimp only at this
    rw [show B m + BitVec.ofNat 64 1080 = G m + BitVec.ofNat 64 1112 from aG hpre 1080] at this
    exact this
  have hcl' := cl_le hpre (a := at' (comP m) 64) (List.mem_append_right _ (List.mem_singleton_self _))
  have e64 : ∀ o, at' (comP m) 64 + BitVec.ofNat 64 o = at' (comP m) (64 + o) := fun o => by
    simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e64, e64] at hcl'
  replace hcl' : (word m.dmem (at' (comP m) 88)).toNat + 2 ^ (word m.dmem (at' (comP m) 80)).toNat ≤ 2 ^ logN m :=
    hcl'
  have hlog := hpre.sh
  have hl30 := len_le hcl' (by omega)
  have L16 : E.load 0 1104 1 = BitVec.ofNat 64 (word m.dmem (at' (comP m) 80)).toNat := by
    have e16 : (G m + BitVec.ofNat 64 1104).toNat = (G m).toNat + 1104 := toNat_add_ofNat _ _ (by omega)
    obtain ⟨m16, -⟩ := part_ok gM gN hk (b := G m + BitVec.ofNat 64 1104) (n := 8) (by omega) (by omega)
    rw [load_eqN rfl (gM.of_kept hk) (by decide)]
    refine wordN1_eq m16 (by omega) ?_
    rw [w1072, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have L24 : E.load 0 1112 8 = word m.dmem (at' (comP m) 88) := by
    rw [hw0 1112 (by decide)]
    exact w1080
  have hr9 : E.regs .r9 = 1#64 := a.r9
  have hrcx : (E.regs .rcx).toNat = 2 ^ logN m := by
    show (reg st.data .rcx).toNat = _
    rw [a.rcx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hlog.2.2.2) (by decide))
  have hrsi' : (E.regs .rsi).toNat = 8 * clN m := by
    show (reg st.data .rsi).toNat = _
    rw [a.rsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrdx : (E.regs .rdx).toNat = 8 * (clN m + 1) := by
    show (reg st.data .rdx).toNat = _
    rw [a.rdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrng := rng_eval (E.regs .r8) (word m.dmem (at' (comP m) 88)) hcl' (by omega)
  walk_keep hp wQo hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso; rw [hrdx, hrsi'] at hc1; omega
  · exfalso; rw [hrdx, hrsi'] at hc1; omega
  · exfalso
    rw [L16, L24, hr9, hrng, hrcx] at hc1
    omega
  ok_split wQo_ok with kp0 si0 sp0 mm0 rg0
  have hww : writesWithin wQo.S2 [] = true := by simp only [writesWithin, mm0, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]
    exact (eval_ptr rfl 32).trans hrsp.symm
  have hc := a.cont
  rw [← hd] at hc
  refine .done _ ⟨hpc1, fx.move hd hsp hm1.df fun r hr => ?_, Nat.le_refl _, ?_, ?_, ?_, ?_, hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm1 kp0 (by simp)
  · refine (reg_of hm1 si0).trans ?_
    simp only [Sym.eval]
    rw [show E.regs .rsi = BitVec.ofNat 64 (8 * clN m) from a.rsi,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addN]
    congr 1
    omega
  · exact (reg_all hm1 kp0 (q := .rdx) (by simp)).trans a.rdx
  · exact (reg_all hm1 kp0 (q := .rcx) (by simp)).trans a.rcx
  · exact (reg_all hm1 kp0 (q := .r9) (by simp)).trans a.r9

end

end

end X86.Pilot.StackOpenHead
