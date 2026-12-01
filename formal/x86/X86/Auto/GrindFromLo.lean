module

public import X86.Auto.GrindFromSearch

/-!
# `grind_from`: the batch loop below ten bits (`step4`: `first_nonce` on batch `b`; `step5`: the next batch or the hit)
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_from_9406dc17
  X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.AddScalar (selfOf)

@[expose] public section

/-- A batch's end as the binary computes it (`cmovb` on the carry of `64 + bb`). -/
theorem enB_eq (bb : BitVec 64) :
    (if 64 + bb.toNat < 2 ^ 64 then 64#64 + bb else BitVec.allOnes 64) = enB bb := by
  unfold enB
  rw [Nat.add_comm, BitVec.add_comm]
  rfl

/-- The tag test (`testb $1, %al`) on a tag one. -/
theorem tag1 [Labels] {env : Env} {j : Nat} (h1 : env.vars j = 1) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval env = false := by
  rw [sev_cmp, ev_bin, ev_var, ev_lit, ev_lit, h1]
  decide

/-- The tag test on a tag zero. -/
theorem tag0 [Labels] {env : Env} {j : Nat} (h0 : env.vars j = 0) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval env = true := by
  rw [sev_cmp, ev_bin, ev_var, ev_lit, ev_lit, h0]
  decide

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- **`first_nonce` on batch `b`.** -/
theorem step4 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0)
    (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c4 (I4 m n0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c5 (fun g' d => I5 m n0 g' d ∧ bN g' = bN g) g' st') st := by
  obtain ⟨⟨hW, hSK, hT, hTp, h21⟩, h22, hbn⟩ := hA.p
  have hn := nwS hpre
  unfold NoWrap at hn
  have hv4 : ((c4.envAt k g st.data).vars 4).toNat % 2 ^ 32 = bitsOf m := by
    rw [vars_envAt, Fixed.rsi hA.fixed]; rfl
  have hl16 := laneN_lt hpre.n4
  have h6 : 64 * bN g < 2 ^ 64 := by have := hN.is.1; have := hN.lt; omega
  refine hA.walk hp w4 (by walk_ret) ?_
  auto_leaves call (
    refine fun st1 hl => (At2H.callStackW hA hfn ok45 rfl (P' := fun g' d => I5 m n0 g' d ∧ bN g' = bN g)
      (fun st1 hm hk hdf _ _ _ => ?_) (fun st1 st2 hm hq => ?_) (fun st1 st2 hm hq _ => ?_) st1 hl).mono
      fun _ h => ⟨_, h⟩
    all_goals
      have hdi := At2H.argFr hA hm (sz := 3496) rfl .rdi 3032 (by decide +kernel)
      have hsp := At2H.argFr hA hm (sz := 3496) rfl .rsp 2928 (by decide +kernel)
      rw [show fb m 3488 = S m from rfl] at hdi hsp
      dsimp only [reg] at hdi hsp
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have hsi := At2H.argV hm .rsi 21 (by decide +kernel)
      have ha : FirstNonce.atOf st1.data = laneN (tIn m) := by
        rw [FirstNonce.atOf, show st1.data.regs.get64 .rsi = _ from hsi, h21, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show laneN (tIn m) < 2 ^ 64 by omega)]
    · exact fnPre hpre hk hfr.1 hdi hsp (by omega) (hdf.trans hpre.df)
    · exact ⟨hq.2.1.mono fun _ h => .inl h, hq.2.2⟩
    · have hT1 := leafCT hpre hA rfl hm (by decide +kernel) hT hTp
      obtain ⟨hW2, hS2, hct⟩ := fnAfter hpre hfr.1 hfr.2 hT1.1 hT1.2 hsp hq
      have e21 : gCH (Skel.idσ [22, 21]) [(.rax, 23), (.rdx, 24)] [] c4 c5
          (relinE (Skel.idσ [22, 21]) c4.toCut c5.toCut w4.S0) (c4.envAt k g st.data) st2.data 21 = g 21 := by
        apply gC_eq_sv (t := .var 21) <;> first | rfl | decide +kernel
      have e22 : gCH (Skel.idσ [22, 21]) [(.rax, 23), (.rdx, 24)] [] c4 c5
          (relinE (Skel.idσ [22, 21]) c4.toCut c5.toCut w4.S0) (c4.envAt k g st.data) st2.data 22 = g 22 := by
        apply gC_eq_sv (t := .var 22) <;> first | rfl | decide +kernel
      have e23 : gCH (Skel.idσ [22, 21]) [(.rax, 23), (.rdx, 24)] [] c4 c5
          (relinE (Skel.idσ [22, 21]) c4.toCut c5.toCut w4.S0) (c4.envAt k g st.data) st2.data 23 =
          st2.data.regs.get64 .rax := gC_eq_reg _ _ _ _ _ _ _ _ 23 .rax rfl
      have e24 : gCH (Skel.idσ [22, 21]) [(.rax, 23), (.rdx, 24)] [] c4 c5
          (relinE (Skel.idσ [22, 21]) c4.toCut c5.toCut w4.S0) (c4.envAt k g st.data) st2.data 24 =
          st2.data.regs.get64 .rdx := gC_eq_reg _ _ _ _ _ _ _ _ 24 .rdx rfl
      reg_is hm .r8 maskT as h8
      reg_of hm .rdx as hdx
      reg_of hm .rcx as hcx
      have hres := fnRes hN.is hN.lt hpre.n4 hpre.bits hbn (d := st1.data) (d' := st2.data)
        (by unfold FirstNonce.tplState; rw [FirstNonce.tplOf, hdi, show (3032 : Nat) = 3008 + 24 from rfl,
          add_ofNat_add]; exact tAt_lanes hT1.1) ha
        (by rw [FirstNonce.maskOf, h8, maskT_eval _ hv4 hpre.bits])
        (by rw [FirstNonce.sOf, hdx, h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h6])
        (by rw [FirstNonce.eOf, hcx, ← h22, enB_eq]) hq
      refine ⟨⟨⟨⟨hW2, hS2, hct.1, hct.2, by rw [e21, h21]⟩, by rw [bN, e22]; exact h22, by rw [bN, e22]; exact hbn⟩,
        by rw [bN, e22, e23, e24]; exact hres⟩, by rw [bN, e22]⟩)

/-- **Back from `first_nonce`**: the next batch, or the hit (the least nonce) to the join. -/
theorem step5 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 3488 [] c5 (I5 m n0) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 3488 [] c4 (I4 m n0) g' st' ∧ bN g' = bN g + 1) ∨
      ∃ g', At2H k m 3488 [] c11 (I11 m n0) g' st') st := by
  obtain ⟨⟨⟨hW, hSK, hT, hTp, h21⟩, h22, hbn⟩, hres⟩ := hA.p
  refine hA.walk hp w5 (by walk_ret) ?_
  auto_leaves cut (
    cut_to [c4 => (
      refine leafToH hA (σ0 := Skel.idσ [21]) (B := c4) (P' := I4 m n0) (by decide +kernel) fun st' hm hc => ?_
      have e22 : edgeG (Skel.idσ [21]) c5 c4 w5.S0 (c5.envAt k g st.data) 22 =
          (Sym.bin .add .W64 (.var 22) (.lit 64)).eval (c5.envAt k g st.data) := by
        apply At2H.g'_eq; decide +kernel
      rw [ev_bin, ev_var, ev_lit, vars_envAt, ap_add, h22] at e22
      have hb : bN g < n0 / 64 := by
        rcases hres with ⟨h1, -, -⟩ | ⟨-, h⟩
        · exact absurd (hc.1.symm.trans (tag1 (env := c5.envAt k g st.data) h1)) (by decide)
        · exact h
      have h6 : 64 * bN g + 64 < 2 ^ 64 := by have := hN.lt; omega
      have hb' : bN (edgeG (Skel.idσ [21]) c5 c4 w5.S0 (c5.envAt k g st.data)) = bN g + 1 := by
        rw [bN, e22, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have e21 : edgeG (Skel.idσ [21]) c5 c4 w5.S0 (c5.envAt k g st.data) 21 = g 21 := by
        apply At2H.g'_eq (v := .var 21); decide +kernel
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have hct := leafCT hpre hA rfl hm (by decide +kernel) hT hTp
      refine ⟨fun _ h => (nomatch h), ⟨⟨hfr.1, hfr.2, hct.1, hct.2, by rw [e21, h21]⟩, ?_, by omega⟩,
        fun hB => .inl ⟨_, hB, hb'⟩⟩
      rw [hb', e22, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one])
    , c11 => (
      refine leafToH hA (σ0 := [(34, .var 24)]) (B := c11) (P' := I11 m n0) (by decide +kernel)
        fun st' hm hc => ⟨fun _ h => (nomatch h), ?_, fun hB => .inr ⟨_, hB⟩⟩
      have e34 : edgeG [(34, .var 24)] c5 c11 w5.S1 (c5.envAt k g st.data) 34 = g 24 := by
        apply At2H.g'_eq (v := .var 24); decide +kernel
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      refine ⟨hfr.1, hfr.2, ?_⟩
      rw [e34]
      rcases hres with ⟨-, h, -⟩ | ⟨h0, -⟩
      · exact h
      · exact absurd (hc.1.symm.trans (tag0 (env := c5.envAt k g st.data) h0)) (by decide))])

end

end

end X86.Auto.GrindFrom
