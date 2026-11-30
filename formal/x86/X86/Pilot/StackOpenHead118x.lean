module

public import X86.Pilot.StackOpenHead118
public import X86.Code.F.Grind

/-!
# `stack_open::open`'s head: the claims' loop's exit, to `grind(13)`'s call (`walk118`)

Walk `StackOpenWalksI.wQx` (RSI = RDX): the `Vec<&StackClaim>`'s header to frame 936 (capacity), 296 (block), 168
(length), the counts to 64, 112, 160; the count's panic (`n + 1 + points ≥ 513`) refuted by `Pre.ck.max`; then the
call: the machine there (`C118`) keeps the config, the claims' `Vec` and the head's frame words.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open

@[expose] public section

/-- `grind`'s label. -/
def grindL : Label := X86.Code.F.Grind.sym

section
variable [XHost] [AllocModel]

/-- **The machine at `grind(13)`'s call**, from the cut `st`: RSP 8 below the frame, `ps` in RDI and R14, 13 in RSI;
the frame's caller words; only the stack written, the registry kept; the config, the claims' `Vec` and the head's
words in the frame. -/
structure C118 (K : Nat) (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = psP m
  rsi : reg d .rsi = BitVec.ofNat 64 13
  r14 : reg d .r14 = psP m
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fr : SameOutside st.data.dmem d.dmem (InStk K m)
  lv : ∀ q, live d.dmem q = live st.data.dmem q
  cfg : CfgF m d.dmem
  clv : ClV m d.dmem
  ws : WordsAt d.dmem (B m) (headWs m)
  lw : WordsAt d.dmem (B m) (loopWs m)

theorem rG24 {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o i : Nat} (ho : o + 8 ≤ 5424)
    (hi : i < 8) : ¬InRange (G m + BitVec.ofNat 64 24) 8 (at' (B m) o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  have e1 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have e2 : (at' (B m) o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
    simp only [at']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  rw [inRange_iff (by rw [e1]; omega), e1, e2]
  omega

/-- **The walk to `grind(13)`'s call.** -/
theorem walk118 {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {R : MachineState → Prop}
    (cont : ∀ st1, C118 K m st st1.data → st1.pc = Labels.label grindL ∧ retOf st1.data = Host.addrOf (k + 142) →
      Eventually stepX R st1) : Eventually stepX R st := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 142)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrsi : st.data.regs.get64 .rsi = st.data.regs.get64 .rdx := a.rsi.trans a.rdx.symm
  have hm : Match E SA118x st.data := by match_with using [SA118x] [hrsp, hrsi] [hG, hal, h0, h8, hGa]
  have hpts := nPts_le hpre
  have hmax : nPts m + (clN m + 1) ≤ 512 := by
    have := hpre.ck.max
    simp only [ringOf, claimsOf, List.length_map, List.length_range, List.length_append,
      List.length_singleton] at this
    exact this
  have hr12 : E.regs .r12 = BitVec.ofNat 64 (clN m + 1) := fx.r12
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (nPts m) := fx.r15
  have hr11 : E.regs .r11 = BitVec.ofNat 64 (lenAt m.dmem (stkV m)) := fx.r11
  walk_keep hp wQx hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    rw [hr12, hr15, addN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc1
    omega
  rotate_left
  · exact absurd trivial hc1
  ok_split wQx_ok with kp0 ax0 si0 di0 sp0 l24 l192 l144 l200 l96 l328 l968 ww rg0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  let Y : BitVec 64 → Prop := fun q => InRange (G m + BitVec.ofNat 64 24) 8 q ∨ SR m 64 72 q ∨ SR m 112 120 q ∨
    SR m 160 176 q ∨ SR m 296 304 q ∨ SR m 936 944 q
  have hf : SameOutside st.data.dmem st1.data.dmem Y :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨pr, hpr, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      simp only [E, Env.ofMachine_regions] at hbq
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
      · refine .inl ?_
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        omega
      · exact .inr (.inl (sr_of_G hpre h1 h2 (by decide)))
      · exact .inr (.inr (.inl (sr_of_G hpre h1 h2 (by decide))))
      · exact .inr (.inr (.inr (.inl (sr_of_G hpre h1 h2 (by decide)))))
      · exact .inr (.inr (.inr (.inr (.inl (sr_of_G hpre h1 h2 (by decide))))))
      · exact .inr (.inr (.inr (.inr (.inr (sr_of_G hpre h1 h2 (by decide))))))
  have hY : ∀ q, Y q → InStk K m q := fun q h => by
    rcases h with h | h | h | h | h | h
    · refine inStk_of hpre (stack_in hpre (b := G m + BitVec.ofNat 64 24) (n := 8) ?_ ?_ h)
      · rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [toNat_add_ofNat _ _ (by omega)]; omega
    all_goals exact sr_stk hpre (by decide) h
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hf.mono hY
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre hfS
  have kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 64 ∨ 72 ≤ o) → (o + 8 ≤ 112 ∨ 120 ≤ o) → (o + 8 ≤ 160 ∨ 176 ≤ o) →
      (o + 8 ≤ 296 ∨ 304 ≤ o) → (o + 8 ≤ 936 ∨ 944 ≤ o) →
      word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho d1 d2 d3 d4 d5 =>
    hf.word fun i hi h => by
      rcases h with h | h | h | h | h | h
      · exact rG24 hpre ho hi h
      · exact sr_off hpre ho hi d1 h
      · exact sr_off hpre ho hi d2 h
      · exact sr_off hpre ho hi d3 h
      · exact sr_off hpre ho hi d4 h
      · exact sr_off hpre ho hi d5 h
  have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wQx.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg0]; rfl) rfl ho
  have hb := fx.cb.blk
  have hblk : ∀ o, o + 8 ≤ (clN m + 1) * 8 →
      word st1.data.dmem (at' (reg st.data .rax) o) = word st.data.dmem (at' (reg st.data .rax) o) := fun o ho =>
    hfS.word fun i hi h => blk_stk hpre hb (by
      have := hb.nw
      unfold NoWrap at this
      rw [inRange_iff this]
      simp only [at']
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega) h
  have h296 : word st1.data.dmem (at' (B m) 296) = reg st.data .rax := by
    rw [aG hpre, hw1 _ (by decide), l328]; rfl
  have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := cf_ofG hpre (CallFrame.walk1 (cf_toG hpre fx.bd.cf) hm1 hwf
    ww (r := 0) (sz := 5456) rfl (by simp [wordsAvoid, shiftWs, svWs]) (by decide))
  refine cont st1 ⟨by show st1.data.regs.get64 .rsp = _; rw [reg_of hm1 sp0]; exact eval_ptr rfl 24,
    (reg_of hm1 di0).trans fx.r14, (reg_of hm1 si0).trans rfl, (reg_all hm1 kp0 (q := .r14) (by simp)).trans fx.r14,
    hcf1, hk1, hfS, hl1, ?_, ?_, ?_, ?_⟩ hpc1
  · refine CfgF.keepX fx.cfg hf hk1 hl1 (fun q h => cfgMiss_stk hpre fx.cfg (hY q h)) ?_
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact kw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨by rw [h296]; exact blk_keep hb hk1 (hl1 _), ?_, ?_, fun j hj => ?_, ?_⟩
    · rw [aG hpre, hw1 _ (by decide), l968]; exact fx.r10
    · rw [aG hpre, hw1 _ (by decide), l200]; exact fx.r12
    · rw [h296, hblk _ (by omega)]; exact fx.cb.el j hj
    · rw [h296, hblk _ (by omega)]; exact fx.ood
  · intro pr hp
    rw [← fx.ws pr hp]
    simp only [headWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      exact kw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro pr hp
    simp only [loopWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have kw' : ∀ o ∈ [96, 120, 144], word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := by
      intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;>
        exact kw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · show word _ (at' (B m) 64) = _
      rw [aG hpre, hw1 _ (by decide), l96]
      show _ = BitVec.ofNat 64 (clN m + 1 + nPts m)
      simp only [Sym.eval]
      rw [hr12, hr15, addN]
    · exact (kw' 96 (by simp)).trans fx.w96
    · show word _ (at' (B m) 112) = _
      rw [aG hpre, hw1 _ (by decide), l144]
      exact hr15
    · exact (kw' 120 (by simp)).trans fx.w120
    · exact (kw' 144 (by simp)).trans fx.w144
    · show word _ (at' (B m) 160) = _
      rw [aG hpre, hw1 _ (by decide), l192]
      exact hr11

end

end

end X86.Pilot.StackOpenHead
