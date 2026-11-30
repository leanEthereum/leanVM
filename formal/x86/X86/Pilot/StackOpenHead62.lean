module

public import X86.Pilot.StackOpenHead62Kit
public import X86.Pilot.StackOpenHead47a

/-!
# `stack_open::open`'s head: the OOD claim's slot and the ring's assertions (`h62`)

Walk `StackOpenWalksI.wRp` (with points) or `wRe` (without): slot `n` gets the OOD claim's address (frame 1056); the
alignment and range of `q_keccak` checked (`Pre.ck`: `al`, `ins`); the counts and the points' block saved; to the
points' loop (`At95 0`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **With points.** -/
theorem h62p {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → 0 < nPts m → ∀ st, At62 C K k m st → Eventually stepX (At95 C K k m 0) st := by
  intro m hpre hnp st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := a.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hb := a.cb.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have eS : (at' (reg st.data .rax) (8 * clN m)).toNat = (reg st.data .rax).toNat + 8 * clN m :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw (Kept.refl _) (b := at' (reg st.data .rax) (8 * clN m)) (n := 8)
    (by omega) (by omega)
  have hsl : ∀ q, InRange (at' (reg st.data .rax) (8 * clN m)) 8 q →
      InRange (reg st.data .rax) ((clN m + 1) * 8) q := fun q h => inR_shift (o := 8 * clN m) h (by omega)
  have oR : RO K m (rgP m) 32 := hpre.ro .ring trivial
  have oP : RO K m (ptsP m) (24 * nPts m) := hpre.ro .ringPts trivial
  have oS : RO K m (stkV m) 24 := hpre.ro .stkH trivial
  have aRP : Apart (rgP m) 32 (ptsP m) (24 * nPts m) := hpre.ap .ring .ringPts trivial trivial (by decide)
  have aRS : Apart (rgP m) 32 (stkV m) 24 := hpre.ap .ring .stkH trivial trivial (by decide)
  have aPS : Apart (ptsP m) (24 * nPts m) (stkV m) 24 := hpre.ap .ringPts .stkH trivial trivial (by decide)
  obtain ⟨rM, rN, rS, -, -⟩ := oR
  obtain ⟨pM, pN, pS, -, -⟩ := oP
  obtain ⟨tM, tN, tS, -, -⟩ := oS
  have hSn := stack_nw' hpre
  have aG2 := apart_G hpre (a := rgP m) (n := 32) (by decide) fun q h => notIn_of_apart rS rN hSn h
  have aG3 := apart_G hpre (a := ptsP m) (n := 24) (by decide) fun q h =>
    notIn_of_apart pS pN hSn (inR_shift (o := 0) (m := 24) (by rwa [BitVec.add_zero]) (by omega))
  have aG4 := apart_G hpre (a := stkV m) (n := 24) (by decide) fun q h => notIn_of_apart tS tN hSn h
  have a12 := apart_blk hb (by decide) (by decide) hsl rM
  have pM24 : Mapped m.dmem (ptsP m) 24 := pM.mono (by omega)
  have a13 := apart_blk hb (by decide) (by decide) hsl pM24
  have a14 := apart_blk hb (by decide) (by decide) hsl tM
  have aG1 := apart_G hpre (a := at' (reg st.data .rax) (8 * clN m)) (n := 8) (by decide) fun q h hs =>
    blk_stk hpre hb (hsl q h) (inStk_of hpre hs)
  have pN24 : NoWrap (ptsP m) 24 := pN.mono (by omega)
  unfold Apart at aRP aRS aPS aG1 aG2 aG3 aG4 a12 a13 a14
  have rN' := rN
  have pN' := pN
  have tN' := tN
  unfold NoWrap at rN' pN' tN'
  let E := Env.ofMachine st.data [(G m, 5456), (at' (reg st.data .rax) (8 * clN m), 8), (rgP m, 32), (ptsP m, 24),
    (stkV m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩, ⟨rM.of_kept hk, rN⟩, ⟨pM24.of_kept hk, pN24⟩, ⟨tM.of_kept hk, tN⟩]
      [hG, h0, h8, eS, hbn, hcl, rN', pN', tN', hnp, aRP, aRS, aPS, aG1, aG2, aG3, aG4, a12, a13, a14]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (clN m) := a.rdi
  have hrbx : st.data.regs.get64 .rbx = rgP m := a.rbx
  have hm : Match E SA62p st.data := by
    match_with using [SA62p] [hrsp, hrdi, hrbx] [hG, hal, h0, h8, hGa, eS, hbn, hcl]
    · have hb1 : E.base 1 = at' (reg st.data .rax) (8 * clN m) := Env.base_eq rfl
      rw [hb1]
      simp only [Sym.eval]
      rw [show E.regs .rdi = BitVec.ofNat 64 (clN m) from hrdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        mulN, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.mul_comm (clN m) 8]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [show E.base 3 = ptsP m from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show E.load 2 8 8 = ptsP m
      rw [load_eq rfl (rM.of_kept hk) (by decide)]
      exact ro_word hpre a.bd (o := .ring) trivial trivial (off := 8) (by simp [oAt])
    · rw [show E.base 4 = stkV m from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show E.load 0 184 8 = stkV m
      rw [load_eq rfl (gM.of_kept hk) (by decide)]
      have := a.ws (152, stkV m) (by simp [headWs])
      rwa [show B m + BitVec.ofNat 64 152 = G m + BitVec.ofNat 64 184 from aG hpre 152] at this
  -- the loads as the entry's values
  have L216 : E.load 2 16 8 = BitVec.ofNat 64 (nPts m) := by
    rw [load_eq rfl (rM.of_kept hk) (by decide)]
    refine (ro_word hpre a.bd (o := .ring) trivial trivial (off := 16) (by simp [oAt])).trans ?_
    simp only [oAt, nPts, lenAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have L224 : E.load 2 24 8 = word m.dmem (at' (rgP m) 24) := by
    rw [load_eq rfl (rM.of_kept hk) (by decide)]
    exact ro_word hpre a.bd (o := .ring) trivial trivial (off := 24) (by simp [oAt])
  have L28 : E.load 2 8 8 = ptsP m := by
    rw [load_eq rfl (rM.of_kept hk) (by decide)]
    exact ro_word hpre a.bd (o := .ring) trivial trivial (off := 8) (by simp [oAt])
  have L316 : E.load 3 16 8 = word m.dmem (ptsP m + BitVec.ofNat 64 16) := by
    rw [load_eq rfl (pM24.of_kept hk) (by decide)]
    exact ro_word hpre a.bd (o := .ringPts) trivial trivial (off := 16) (by show 16 + 8 ≤ 24 * nPts m; omega)
  have L416 : E.load 4 16 8 = word m.dmem (stkV m + BitVec.ofNat 64 16) := by
    rw [load_eq rfl (tM.of_kept hk) (by decide)]
    exact ro_word hpre a.bd (o := .stkH) trivial trivial (off := 16) (by simp [oAt])
  have ck := hpre.ck
  have hqv := qv_pos hnp
  have al := ck.al
  have ins := ck.ins
  rw [hqv] at al ins
  have hpts : nPts m ≤ 512 := by
    have := ck.max
    simp only [ringOf, List.length_map, List.length_range] at this
    exact Nat.le_trans (Nat.le_add_right _ _) this
  have ins' : (word m.dmem (at' (rgP m) 24)).toNat + 2 ^ (word m.dmem (ptsP m + BitVec.ofNat 64 16)).toNat ≤
      (word m.dmem (stkV m + BitVec.ofNat 64 16)).toNat := ins
  have hlen : (word m.dmem (stkV m + BitVec.ofNat 64 16)).toNat < 2 ^ 64 := (word _ _).isLt
  have hq64 : (word m.dmem (ptsP m + BitVec.ofNat 64 16)).toNat < 64 := by
    refine Nat.lt_of_not_le fun h => ?_
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h2 (Nat.le_trans (Nat.le_add_left _ _) ins')) hlen)
      (Nat.lt_irrefl _)
  have hnz : ∀ x : Nat, x ≤ 512 → (BitVec.ofNat 64 x).toNat = 0 → x = 0 := fun x hx h => by
    rw [BitVec.toNat_ofNat] at h; omega_only [h, hx]
  have hc := a.cont
  rw [psOf_congr a.psb] at hc
  walk_keep hp wRp hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso; rw [L216] at hc1; exact absurd (hnz _ hpts hc1.2) (by omega)
  · exfalso; rw [L216] at hc1; exact absurd (hnz _ hpts hc1.2.2) (by omega)
  · exfalso; rw [L216] at hc1; exact absurd (hnz _ hpts hc1.2.2) (by omega)
  · exfalso
    have h := hc1.1
    rw [L224, L316, and63 hq64, bzhi_small _ hq64] at h
    exact h al
  · exfalso
    have h := hc1.1
    have h2q : (BitVec.ofNat 64 (2 ^ (word m.dmem (ptsP m + BitVec.ofNat 64 16)).toNat)).toNat =
        2 ^ (word m.dmem (ptsP m + BitVec.ofNat 64 16)).toNat :=
      by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hq64)
    rw [L224, L316, L416, and63 hq64, shl1 hq64, add_toNat (by rw [h2q]; omega_only [ins', hlen]), h2q] at h
    omega_only [h, ins']
  -- the main leaf
  ok_split wRp_ok with kp0 cx0 dx0 si0 sp0 r100 r110 r120 r140 r150 l176 l128 l152 l10 ww0 rg0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  let Y : BitVec 64 → Prop := fun q => SR m 96 104 q ∨ SR m 120 128 q ∨ SR m 144 152 q
  have hfw : SameOutside st.data.dmem st1.data.dmem (fun q => Y q ∨ InRange (at' (reg st.data .rax) (8 * clN m)) 8 q) :=
    (hm1.sameOutside_within hwf ww0).mono fun q ⟨pr, hpr, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inl (.inl (sr_of_G hpre h1 h2 (by decide)))
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inl (.inr (.inl (sr_of_G hpre h1 h2 (by decide))))
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inl (.inr (.inr (sr_of_G hpre h1 h2 (by decide))))
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        refine .inr ?_
        dsimp only at h1 h2
        rw [inRange_iff (by rw [eS]; omega), eS]
        omega
  have hf : SameOutside st.data.dmem st1.data.dmem (fun q => Y q ∨ InRange (reg st.data .rax) ((clN m + 1) * 8) q) :=
    hfw.mono fun q h => h.elim .inl fun h => .inr (hsl q h)
  have hY : ∀ q, Y q → InStk K m q := fun q h => by
    rcases h with h | h | h <;> exact sr_stk hpre (by decide) h
  have hsp1 : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  obtain ⟨hbd, hkp1, hps1, hl1⟩ := body_blk hpre a.bd a.kp hb hY hf hk1 hsp1 hm1.df fun pr hp j hj h => by
    rcases h with h | h | h <;> exact sr_sv hpre (by decide) pr hp j hj h
  have kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 96 ∨ 104 ≤ o) → (o + 8 ≤ 120 ∨ 128 ≤ o) → (o + 8 ≤ 144 ∨ 152 ≤ o) →
      word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho d1 d2 d3 =>
    hf.word fun i hi h => by
      rcases h with (h | h | h) | h
      · exact sr_off hpre ho hi d1 h
      · exact sr_off hpre ho hi d2 h
      · exact sr_off hpre ho hi d3 h
      · exact blk_stk hpre hb h (inStk_frame hpre ho hi)
  have hcfg : CfgF m st1.data.dmem := CfgF.keepX a.cfg hf hk1 hl1
    (fun q h => h.elim (fun h => cfgMiss_stk hpre a.cfg (hY q h)) fun h => a.cb.cm q h) (by
      intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact kw _ (by decide) (by decide) (by decide) (by decide))
  have hrax : reg st1.data .rax = reg st.data .rax := reg_all hm1 kp0 (q := .rax) (by simp)
  have hslot : word st1.data.dmem (at' (reg st.data .rax) (8 * clN m)) = at' (B m) 1056 := by
    have e := hm1.word hwf (r := 1) (sz := 8) (o := 0) (by rw [rg0]; rfl) rfl (by decide)
    rw [BitVec.add_zero] at e
    rw [e, l10]
    exact (eval_ptr rfl 1088).trans (aG hpre 1056).symm
  have hel : ∀ i < clN m, word st1.data.dmem (at' (reg st.data .rax) (8 * i)) = at' (clP m) (32 * i) := by
    intro i hi
    rw [← a.cb.el i hi]
    have e2 : ∀ t < 8, (at' (reg st.data .rax) (8 * i) + BitVec.ofNat 64 t).toNat =
        (reg st.data .rax).toNat + 8 * i + t := fun t ht => by
      simp only [at']
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega
    refine hfw.word fun t ht h => ?_
    have hin : InRange (reg st.data .rax) ((clN m + 1) * 8) (at' (reg st.data .rax) (8 * i) + BitVec.ofNat 64 t) := by
      rw [inRange_iff (by omega), e2 t ht]
      omega
    rcases h with h | h
    · exact blk_stk hpre hb hin (hY _ h)
    · rw [inRange_iff (by rw [eS]; omega), eS, e2 t ht] at h
      omega
  have hcb : ClBlk m st1.data.dmem (reg st1.data .rax) (clN m) := by
    rw [hrax]
    exact ⟨blk_keep hb hk1 (hl1 _), hel, a.cb.cm.congr fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide) (by decide) (by decide)⟩
  have hws : WordsAt st1.data.dmem (B m) (headWs m) := fun pr hp => by
    rw [← a.ws pr hp]
    simp only [headWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      exact kw _ (by decide) (by decide) (by decide) (by decide)
  have hpsb : ∀ q, PsBytes m.dmem (psP m) q → st1.data.dmem.get? q = m.dmem.get? q :=
    fun q hq => (hps1 q hq).trans (a.psb q hq)
  have hc1' : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st1.data.dmem (psP m)) := by
    rw [psOf_congr hpsb]; exact hc
  have hw0 : ∀ o, o + 8 ≤ 5456 → word st.data.dmem (G m + BitVec.ofNat 64 o) = E.load 0 o 8 := fun o ho =>
    (load_eq rfl (gM.of_kept hk) ho).symm
  have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wRp.S5.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg0]; rfl) rfl ho
  have hn64 : clN m + 1 < 2 ^ 64 := by omega
  refine .done _ ⟨hpc1, ⟨hbd, hcfg, hcb, by rw [hrax]; exact hslot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hws, hpsb, hkp1, ?_⟩,
    Nat.zero_le _, ?_, ?_, hc1'⟩
  · -- r10
    refine (reg_of hm1 r100).trans ?_
    show E.load 0 1296 8 = _
    rw [← hw0 1296 (by decide)]
    exact (show G m + BitVec.ofNat 64 1296 = at' (B m) 1264 from (aG hpre 1264).symm) ▸ a.w1264
  · -- r12
    refine (reg_of hm1 r120).trans ?_
    simp only [Sym.eval]
    rw [show E.regs .rdi = BitVec.ofNat 64 (clN m) from hrdi, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      addN]
  · -- r11
    refine (reg_of hm1 r110).trans ?_
    show E.load 4 16 8 = _
    rw [L416]
    simp only [lenAt, stkV, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · -- r15
    exact (reg_of hm1 r150).trans L216
  · -- r14
    refine (reg_of hm1 r140).trans ?_
    show E.load 0 136 8 = _
    rw [← hw0 136 (by decide)]
    have := a.ws (104, psP m) (by simp [headWs])
    rwa [show B m + BitVec.ofNat 64 104 = G m + BitVec.ofNat 64 136 from aG hpre 104] at this
  · -- w96
    rw [aG hpre]
    refine (hw1 128 (by decide)).trans ?_
    rw [l128]
    exact hrdi
  · -- w144
    rw [aG hpre]
    refine (hw1 176 (by decide)).trans ?_
    rw [l176]
    exact L28
  · -- w120
    rw [aG hpre]
    refine (hw1 152 (by decide)).trans ?_
    rw [l152]
    exact L224
  · -- rcx
    refine (reg_of hm1 cx0).trans ?_
    show E.load 2 8 8 = _
    rw [L28]
    simp only [at', Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  · -- rsi
    refine (reg_of hm1 si0).trans ?_
    simp only [Sym.eval]
    rw [L216, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, mulN, mulN, addN]
    congr 1
    omega


end

end

end X86.Pilot.StackOpenHead
