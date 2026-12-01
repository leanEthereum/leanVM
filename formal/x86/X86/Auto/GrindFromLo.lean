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
  obtain ⟨⟨hK, h21⟩, h22, hbn⟩ := hA.p
  have hv4 : ((c4.envAt k g st.data).vars 4).toNat % 2 ^ 32 = bitsOf m := by
    rw [vars_envAt, Fixed.rsi hA.fixed]; rfl
  refine hA.walk hp w4 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hfn ok45 (fun g' d => I5 m n0 g' d ∧ bN g' = bN g)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rsp] with (S m)
      rw [h21] at hsi
      have hK1 := kpLeaf hpre hA rfl hm (by decide +kernel) (by decide +kernel) hK
    case pre => exact fnPreS hpre hk hK1 hdi hsp hsi (hdf.trans hpre.df)
    case foot => exact ⟨hq.2.1.mono fun _ h => .inl h, hq.2.2⟩
    case post =>
      reg_is hm .r8 maskT as h8
      auto_args hA hm [.rdx, .rcx] with (S m)
      rw [enB_eq] at hcx
      rw [h22] at hdx hcx
      have hres := fnPost hpre hN hbn hK1 hdi hsp hsi h8 hv4 hdx hcx hq
      auto_vcl [I5, I4, Srch, bN])

/-- **Back from `first_nonce`**: the next batch, or the hit (the least nonce) to the join. -/
theorem step5 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 3488 [] c5 (I5 m n0) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 3488 [] c4 (I4 m n0) g' st' ∧ bN g' = bN g + 1) ∨
      ∃ g', At2H k m 3488 [] c11 (I11 m n0) g' st') st := by
  obtain ⟨⟨⟨hK, h21⟩, h22, hbn⟩, hres⟩ := hA.p
  refine hA.walk hp w5 (by walk_ret) ?_
  auto_leaves cut (
    cut_to [c4 => (
      auto_toL hA c4 (I4 m n0) [I4, Srch, bN] with (Skel.idσ [21]) pre (
        have hb : bN g < n0 / 64 := by
          rcases hres with ⟨h1, -, -⟩ | ⟨-, h⟩
          · exact absurd (hc.1.symm.trans (tag1 (env := c5.envAt k g st.data) h1)) (by decide)
          · exact h
        have h6 : 64 * bN g + 64 < 2 ^ 64 := by have := hN.lt; omega
        have hK1 := kpLeaf hpre hA rfl hm (by decide +kernel) (by decide +kernel) hK)),
    c11 => (
      auto_toL hA c11 (I11 m n0) [I11] with [(34, .var 24)] pre (
        have hfr := frLeaf hpre hK.1 hK.2.1 (At2H.leafFr hA rfl hm (by decide +kernel))
        have h24 : g 24 = BitVec.ofNat 64 n0 := by
          rcases hres with ⟨-, h, -⟩ | ⟨h0, -⟩
          · exact h
          · exact absurd (hc.1.symm.trans (tag0 (env := c5.envAt k g st.data) h0)) (by decide)))])

end

end

end X86.Auto.GrindFrom
