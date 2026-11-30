module

public import X86.Pilot.ADGrind15
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the exit (`step252`) and the step (`grindOk`)

After `powers`: with claims, the low weights' loop's head (274, `C3` at claim 0); with none, `powers`' vector is empty
(capacity zero, so no `free`) and the low rounds' head (326, `C4` at round 0).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

theorem shl4 (i : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **To the low weights or the low rounds** (252 to 274 or 326). -/
theorem step252 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat}
    (hn : IsNonce (f1 (inOf m)) lamBits n) {st : MachineState} (hA : A252 k K m n st) :
    Eventually stepX (fun st' => (∃ P, C3 k K m n 0 P st') ∨ (nc m = 0 ∧ C4 k K m n 0 st')) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 319)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 264 := hA.r14.trans (r0_fa m rfl).symm
  have hm : Match E S252 st.data := by match_with using [S252] [hrsp, hr14] []
  ok_split w252_ok with k0 ax0 bx0 bp0 sp0 r120 r130 r140 r150 m56a m184a ww0 rg0 k1 ax1 di1 sp1 r141 ra1 m56b
    m184b ww1 rg1 k2 ax2 bp2 sp2 r132 r142 r152 m8 m24 m16 m32 m56c m184c ww2 rg2
  have hbxE : E.regs .rbx = BitVec.ofNat 64 (nc m) := hA.rbx
  have hld : ∀ o, o + 8 ≤ 1032 → E.load 0 o 8 = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hR.1 ho
  have hl264 : E.load 0 264 8 = BitVec.ofNat 64 (nc m) := by
    rw [hld _ (by decide), r0_fa m (o := 256) rfl]; exact hA.pcap
  have hl272 : E.load 0 272 8 = word st.data.dmem (fa m 264) := by rw [hld _ (by decide), r0_fa m (o := 264) rfl]
  have hncl := nc_lt m
  have hnc := hpre.c2
  have hnp := hpre.n32
  refine walk_then hp w252 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- No claims: the low rounds.
    have hz : nc m = 0 := by
      have := and_cond E hncl hbxE hc1.2.1
      exact of_decide_eq_true this.symm
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    obtain ⟨hB, hH, hsm, hfs, hms, hcs, hlw, -, -, hws⟩ := m252_keep (pc := st1.pc) hpre hA hf1
      (fun q ⟨p, hp, a, b⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (dsimp only at a b; omega)) hk1 hm1.df
      ((reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m)))
    rw [hz] at hH hlw
    refine .done _ (.inr ⟨hz, hpc1, hB, hn, by decide, ?_, ?_, ?_, ?_, ?_, ?_, hws, hfs, heap_drop0 hH, hms, hcs,
      ?_, ?_⟩)
    · rw [reg_of hm1 r150]; rfl
    · rw [reg_of hm1 bx0]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
    · rw [reg_of hm1 r140]; exact (eval_ptr rfl 240).trans (r0_fa m rfl)
    · rw [reg_of hm1 r120]; exact (eval_ptr rfl 64).trans (r0_fa m rfl)
    · rw [reg_of hm1 r130]; exact (eval_ptr rfl 112).trans (r0_fa m rfl)
    · rw [reg_of hm1 bp0]
      show E.load 0 1024 8 = _
      rw [hld _ (by decide), ADGrind.r0_1024 hpre]
      exact hA.bd.args.2
    · show vecV _ (sv m) = (inOf m).sums
      rw [inOf_sums]; exact sums_vec hpre hsm
    · show vecV _ (fa m 104) = lowW gS (inOf m) (gl (inOf m) n).2
      rw [lowW_nil _ _ _ (by rw [inOf_sums, vecV_len, hpre.s1024, hz])]
      exact hlw
  · -- No claims and a nonempty block: impossible.
    exfalso
    have a := and_cond E hncl hbxE hc1.2.1
    have b := ld_cond E hncl hl264 hc1.1
    rw [← a] at b
    exact absurd b (by decide)
  · -- Claims: the low weights.
    have hnz : nc m ≠ 0 := by
      have := and_cond E hncl hbxE hc1.1
      exact fun h => by rw [h] at this; exact absurd this (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    obtain ⟨hB, hH, hsm, hfs, hms, hcs, hlw, hlwl, hpw, hws⟩ := m252_keep (pc := st1.pc) hpre hA hf1
      (fun q ⟨p, hp, a, b⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> (dsimp only at a b; omega)) hk1 hm1.df
      ((reg_of hm1 sp2).trans ((eval_ptr rfl 8).trans (r0_8 m)))
    have hw1 : ∀ o, o + 8 ≤ 1032 →
        word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w252.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg2]; rfl) rfl ho
    have hl128 : E.load 0 128 8 = BitVec.ofNat 64 (1024 * nc m) := by
      rw [hld _ (by decide), r0_fa m (o := 120) rfl, show fa m 120 = fa m 104 + BitVec.ofNat 64 16 from
        (fa_off m 104 16).symm]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hA.lwl
    have hl120 : E.load 0 120 8 = ptrAt st.data.dmem (fa m 104) := by
      rw [hld _ (by decide), r0_fa m (o := 112) rfl]
      exact congrArg (word st.data.dmem) (fa_off m 104 8).symm
    have hptr1 : ptrAt st1.data.dmem (fa m 104) = ptrAt st.data.dmem (fa m 104) := by
      show word _ (fa m 104 + BitVec.ofNat 64 8) = word _ (fa m 104 + BitVec.ofNat 64 8)
      rw [fa_off, ← r0_add]
      exact lim_word hf1 (by omega) (by decide) (by decide)
    have hn1024 : E.load 0 1016 8 = BitVec.ofNat 64 (nc m) := nc_load hpre hA.bd
    refine .done _ (.inl ⟨(word st.data.dmem (fa m 264), nc m), hpc1, hB, hn, Nat.pos_of_ne_zero hnz, ?_, ?_, ?_,
      ?_, fun p hp => ?_, hfs, ⟨Nat.le_refl _, hpw⟩, hH, hA.pnw, hA.pmap.of_kept hk1, hms, hcs, ?_, hsm⟩)
    · rw [reg_of hm1 r132]; rfl
    · rw [reg_of hm1 bp2]; rfl
    · rw [reg_of hm1 r152]; show E.load 0 272 8 = _; rw [hl272]; exact (BitVec.add_zero _).symm
    · rw [reg_of hm1 r142]
      show BinOp.apply .shl .W64 (E.load 0 280 8) (BitVec.ofNat 64 4) = _
      rw [hld _ (by decide), r0_fa m (o := 272) rfl, hA.plen, shl4, Nat.sub_zero]
    · have hG : ∀ o, word st1.data.dmem (G m + BitVec.ofNat 64 o) =
          word st1.data.dmem (R0 m + BitVec.ofNat 64 (o + 8)) := fun o => by rw [r0_add]; rfl
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
      · show word _ (G m + BitVec.ofNat 64 0) = _
        rw [hG, hw1 _ (by decide), m8]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (E.load 0 128 8) = _
        rw [hl128, addN]
        congr 1
        omega
      · show word _ (G m + BitVec.ofNat 64 8) = _
        rw [hG, hw1 _ (by decide), m16, Nat.mul_zero, BitVec.add_zero, hptr1]
        exact hl120
      · show word _ (G m + BitVec.ofNat 64 16) = _
        rw [hG, hw1 _ (by decide), m24]
        exact hl128
      · show word _ (G m + BitVec.ofNat 64 24) = _
        rw [hG, hw1 _ (by decide), m32]
        show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.load 0 1016 8) (BitVec.ofNat 64 8))
          (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E.load 0 1016 8) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)) = _
        rw [hn1024, mulN, mulN, addN]
        congr 1
        omega
      · show word _ (G m + BitVec.ofNat 64 48) = _
        rw [hG, hw1 _ (by decide), m56c]
        exact hl272
      · exact hws _ (by simp)
      · show word _ (G m + BitVec.ofNat 64 176) = _
        rw [hG, hw1 _ (by decide), m184c]
        exact hl264
      · exact hws p (List.mem_cons_of_mem _ hp)
    · rw [lowWTo_zero, inOf_sums, vecV_len, hpre.s1024]
      exact hlw

/-- **The grind and `powers`** (158 to 274 or 326). -/
theorem grindOk {k : Nat} : GrindOk k K Kc D := fun hp hc m hpre st hC2 => by
  obtain ⟨n, hn, hn1⟩ := hpre.nonce
  refine Eventually.bind (step158 hp hc hpre hC2) fun st1 h1 => ?_
  refine Eventually.bind (step168 hp hc hpre h1) fun st2 h2 => ?_
  refine Eventually.bind (step183 (n := n) hp hpre h2) fun st3 h3 => ?_
  refine Eventually.bind (searchLoop hp hc hpre hn hn1 h3) fun st4 h4 => ?_
  refine Eventually.bind (step196 hp hc hpre h4) fun st5 h5 => ?_
  refine Eventually.bind (step207 hp hc hpre h5) fun st6 h6 => ?_
  refine Eventually.bind (step210 hp hc hpre h6) fun st7 h7 => ?_
  refine Eventually.bind (step230 hp hc hpre h7) fun st8 h8 => ?_
  refine Eventually.bind (step245 hp hc hpre h8) fun st9 h9 => ?_
  exact Eventually.mono (step252 hp hpre hn h9) fun st' h' => ⟨n, h'⟩

end

end

end X86.Pilot.ADGrind
