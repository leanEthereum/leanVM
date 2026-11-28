/-
  Rv64mc.Proof.MainT.SPa

  `main`'s part `SPa` (template labels 168 to 192): at the path loop's head, the reader's words left checked (at least
  two, the leaf's length at most what is left after them, else `halt`), the leaf's buffer by the guest crate's
  `try_allocate_in` (`Err` to `handle_error`), then `ILe` for an empty leaf or `ILf` at the copy loop's entry. The
  call is through `try_allocate_in`'s total contract (`TryAllocRv64SpecT`), a hypothesis; `Fr` and `PA` are kept by
  `keepR`.

  ## Main results

  * `taPtr_res`, `res_out`, `mbuf_ta`, `ile_of`, `ilf_of`, `sPa`
-/

import Rv64mc.Proof.MainT.SPaKeep
import Rv64mc.Proof.Runtime.TryAllocateInT

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- The pointer word of `try_allocate_in`'s result at `sp + 0xe8`. -/
theorem taPtr_res (top : Word) : taPtrAt (top + 18446744073709551432#64) = top + 18446744073709551448#64 := by
  simp only [taPtrAt, Layouts.RawVecInner.ptr]; rw [BitVec.add_assoc]; rfl

/-- The callee's `out` at `main`'s result slot lies in the stack. -/
theorem res_out {top a : Word} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (ha : InRange (top + 18446744073709551432#64) tryAllocBytes a) :
    top.toNat - 184 ≤ a.toNat ∧ a.toNat < top.toNat - 160 := by
  unfold InRange at ha; simp only [tryAllocBytes] at ha
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ha
  omega

/-- **A buffer `try_allocate_in` returned**, `n` elements of `s` bytes, is `MBuf` after any memory whose `NEXT` is at
    most the call's. -/
theorem mbuf_ta {Mp M X : MachineState} {n p c : Word} {s : Nat} (hnp : (env.next Mp).toNat ≤ (env.next M).toNat)
    (h : n.toNat * s < 2 ^ 63 ∧ ((n.toNat * s = 0 ∧ c = 0#64 ∧ p = 8#64) ∨
      (n.toNat * s ≠ 0 ∧ c = n ∧ env.Fresh M X p (n.toNat * s) ∧ p.toNat % 8 = 0))) :
    MBuf env Mp X p (s * n.toNat) := by
  rw [Nat.mul_comm]
  rcases h.2 with ⟨h0, -⟩ | ⟨-, -, ⟨h1, h2⟩, h3⟩
  · exact .inl h0
  · exact .inr ⟨by omega, h2, h3⟩

/-- **`ILe` after the leaf's `try_allocate_in`** at label 182. -/
theorem ile_of {M0 Mh Mp M X : MachineState} {R R' : Reg → Word} {k j : Nat}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hF : Fr env ret top regs m M0 R M) (hP : PA env top M0 Mh Mp k j R M)
    (hf : env.Frame (top + 18446744073709551200#64) (InRange (top + 18446744073709551432#64) tryAllocBytes) M X)
    (hst : env.Static X) (hcode : X.code = M.code)
    (hpost : X.getMem (top + 18446744073709551432#64) = 0#64 →
      (M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat < 2 ^ 63 ∧
      (((M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat = 0 ∧
        X.getMem (taCapAt (top + 18446744073709551432#64)) = 0#64 ∧
        X.getMem (taPtrAt (top + 18446744073709551432#64)) = 8#64) ∨
      ((M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat ≠ 0 ∧
        X.getMem (taCapAt (top + 18446744073709551432#64)) =
          M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) ∧
        env.Fresh M X (X.getMem (taPtrAt (top + 18446744073709551432#64)))
          ((M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat) ∧
        (X.getMem (taPtrAt (top + 18446744073709551432#64))).toNat % 8 = 0)))
    (htag : X.getMem (top + 18446744073709551432#64) = 0#64)
    (h1 : ¬M.getMem (top + 18446744073709551280#64) = 0#64) (h2 : ¬M.getMem (top + 18446744073709551280#64) = 1#64)
    (h3 : M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) ≤
      M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64)
    (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8) (r9 : R' .x9 = R .x9)
    (r20 : R' .x20 = R .x20) (r21 : R' .x21 = X.getMem (top + 18446744073709551448#64))
    (r22 : R' .x22 = M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64))
    (r24 : R' .x24 = M.getMem (top + 18446744073709551272#64) + 16#64)
    (r25 : R' .x25 = M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64)
    (r10 : R' .x10 = M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) <<< 3) :
    ILe k j env ret top regs m R' X := by
  have hlay := env.layout
  have hM := hF.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hM1, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := res_out hlim htop ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hcode hst
  have hG : Grow env M X := grow_call hf hnxM fun a ha => by have := res_out hlim htop ha; omega
  obtain ⟨hFr, hPA⟩ := keepR hlim hF hP hM1 (fun B hB _ => hB.trans hG) hG.1
    (fun a ha => rd a (by omega) fun ho => by have := res_out hlim htop ho; omega) (r2.trans hF.1.symm) r8 r9 r20
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hq0, hq8, hql⟩ := hF.2.2.1
  simp only [e1, e2] at hq0 hq8 hql
  generalize M.getMem (top + 18446744073709551272#64) = q at hq0 hq8 hql r24 r22 h3 hpost r10
  generalize M.getMem (top + 18446744073709551280#64) = l at hql h1 h2 h3 r25
  generalize M.getMem (q + 8#64) = n at hpost h3 r22 r10
  have hl1 : l ≠ 0#64 := h1
  have hl0 : 2 ≤ l.toNat := by
    have a1 : l.toNat ≠ 0 := fun h => hl1 (BitVec.eq_of_toNat_eq (by simpa using h))
    have a2 : l.toNat ≠ 1 := fun h => h2 (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have el : (l + 18446744073709551614#64).toNat = l.toNat - 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnl : n.toNat ≤ l.toNat - 2 := by rw [← el]; exact BitVec.le_def.1 h3
  have hb := mbuf_ta (Mp := Mp) hnp (hpost htag)
  rw [taPtr_res, ← r21] at hb
  refine ⟨M0, Mh, Mp, hFr, hPA, by rw [r22]; exact hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r24, toNat_add_ofNat (by omega)]; omega
  · rw [r24, toNat_add_ofNat (by omega)]; omega
  · rw [r24, r25, toNat_add_ofNat (by omega), el]; omega
  · rw [r22, r25, el]; exact hnl
  · rw [r10, r22, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- **`ILf` at the copy loop's entry** from `ILe` with the leaf not empty. -/
theorem ilf_of {k j : Nat} {R : Reg → Word} {M : MachineState} (h : ILe k j env ret top regs m R M)
    (h22 : ¬R .x22 = 0#64) (h11 : R .x11 = R .x21 + R .x10) (h12 : R .x12 = R .x24) (h13 : R .x13 = R .x21) :
    ILf k j env ret top regs m R M := by
  obtain ⟨M0, Mh, Mp, hF, hP, hB, hRd⟩ := h
  have hn : (R .x22).toNat ≠ 0 := fun h => h22 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hB' := hB
  rcases hB' with hB' | ⟨-, hB2, -⟩
  · omega
  have hX := (env.next M).isLt
  refine ⟨M0, Mh, Mp, hF, hP, hB, hRd, h22, ?_, 0, by omega, by rw [h12]; omega, by rw [h13]; omega⟩
  rw [h11, BitVec.toNat_add, hRd.2.2.2.2]; omega

/-- **`SPa`**: from `IPa k i`, `ILf k i` or `ILe k i`, or the abort. -/
theorem sPa (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 416 + needT ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needT)
    (herr : Aborts env p L.handleError.idx 0) (hhalt : Aborts env p L.halt.idx 0) :
    SPa env p i need := by
  intro k j Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gLf : Goes env p i Q ret top rest regs m 386 (ILf k j) := houts (386, ILf k j) (by simp)
  have gLe : Goes env p i Q ret top rest regs m 396 (ILe k j) := houts (396, ILe k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts hC
  obtain ⟨M0, Mh, Mp, hF, hP⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hq0, hq8, hql⟩ := hF.2.2.1
  simp only [e1, e2] at hq0 hq8 hql
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR
  rv_symT hp stop [386, 396] with [hL, hlim] using [hhalt, herr, hta]
  · exact .inr (by rw [e432, esp]; omega)
  · simp only [tryAllocBytes]; omega
  · decide
  · decide
  · decide
  · decide
  · exact .inr ⟨by rw [e432]; omega, by rw [e432]; simp only [tryAllocBytes]; omega⟩
  · rw [e432]; omega
  · exact hret4_14.2.1
  · exact gLe _ _ (ile_of hlim htop hF hP hret4_14 hret4_15 hret4_18 hret4_16 hc_4 hc_1 hc_2 hc_3
      rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · exact gLf _ _ (ilf_of (ile_of hlim htop hF hP hret4_14 hret4_15 hret4_18 hret4_16 hc_4 hc_1 hc_2 hc_3
      rfl rfl rfl rfl rfl rfl rfl rfl rfl) hc rfl rfl rfl)

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sPa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sPa
