module

public import NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.Open1

/-!
# `verify_keccak`: the committed outputs' word

`b42`: the first opening's value into X28 and frame offset 96, `read_scalar` into the frame's `Option<EW>` at
2608; `b43` checks its tag. At `b44`: `AtR`.
-/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVm.Transcript NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {cs : Array ColumnClaimW}
  {inst output : Array EW} {m0 : MachineData}

/-- **The committed outputs' word** (`b42`, `b43`). -/
theorem stepRead1 (hp : Placed code k) (h : P0 a s cs inst output m0) (hn : Nums a inst m0)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    {m : MachineData} {s1 : TState} {cj : KeccakClaimW} {sl ws : Array EW} {v : EW}
    (ho : AtO a s cs inst output m0 m s1 cj sl ws v)
    (cont : ∀ m' s' w, AtR a s cs inst output m0 m' s' cj sl ws v w →
      Eventually (step1 Host.exe) (Goal a s cs inst output m0) ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.VerifyKeccak.b44Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s cs inst output m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyKeccak.b42Offset)⟩ := by
  have ev := ho.val.2
  rw [show off (loc m0 2608) 8 = loc m0 2616 from loc_add m0 2608 8] at ev
  have ec := load_ew (env := envM m0 m) (r := 0) (o := 2616) ev
  have hwf := envM_wf hn ho.mid.fr
  refine callC hn (b42_in_code.trans hp.1 (by simp [b42])) run_b42 ho.mid.fr
    (matchM hn ho.mid.fr) hwf rfl (Lb := [(96, 104)]) (L := [(2608, 2632)]) (O := [(0, 0, 688)])
    (lo := 2608) (n := 24) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hrs a s1) (fun st hm1 hfr1 ↦ ?_) (fun st m' hm1 hfr1 hq ↦ ?_)
    fun st m2 hm1 hfr1 hq hfr2 hcs2 hb hc hkt ↦ ?_
  all_goals
    have e0 : st.regs.X0.toBitVec = loc m0 2608 := reg_loc hm1 (r := .X0) (o := 2608) rfl
    have e1 : st.regs.X1 = m0.regs.X0 :=
      (reg_of hm1 (r := .X1) (v := .reg .X19) rfl rfl).trans ho.mid.regs.x19
  · refine ⟨stackOk_of hn hfr1 (by decide), rcAt_of h hn hfr1 (by decide), ?_, ?_, ?_⟩
    · rw [e1]
      exact (Chg.block (L := [(96, 104)]) hn hm1 hwf (by decide)).ts hn (hm1.kept hwf)
        (by decide) (by decide) (by decide) ho.ts
    · rw [e1]; exact tok_of hn hfr1 (by decide)
    · rw [e0, e1]; exact outOk_loc hn hfr1 (by decide) (by decide)
  · obtain ⟨-, -, hs, hsv⟩ := hq
    refine ⟨NativeRustcVm.SameOutside.mono hs fun q hq ↦ ?_, hsv⟩
    rw [e0, e1] at hq
    rcases hq with hq | hq | hq
    · exact ws_loc hn (o := 2608) (n := 24) (by decide) (by decide) hq
    · exact ws_ob0 hn (i := 0) (n := 688) (by decide) (by decide) (by decide) (by decide) hq
    · exact ws_stk hn hfr1 (by decide) hq
  obtain ⟨hv, hnx, -, -⟩ := hq
  rw [e0] at hv
  rw [e1] at hnx
  have T := hb.trans hc
  have hmid2 : Mid m0 m2 := Mid.chg hn ho.mid hfr2
    (regs_kept (matchM hn ho.mid.fr) hm1 (by decide) hcs2) T (by decide) (by decide)
  have hcl2 := T.cls hn (by decide) (by decide) (by decide) ho.cls
  have x28 : m2.regs.getXReg .X28 = v.c0 := by
    rw [hcs2 .X28 rfl]; exact reg_of hm1 (r := .X28) (v := .load 0 2616 8) rfl ec.1
  have w96 : NativeRustcVm.WordAt st.dmem (loc m0 96) v.c1 := by
    have hw := Sumcheck.Match.wordAt_write hm1 (r := 0) (o := 96) (v := .load 0 2624 8)
      rfl (by decide) (by decide)
    simpa only [Sym.eval, ec.2, UInt64.ofBitVec_toBitVec] using hw
  have x29 : (m2.regs.getXReg .X29).toBitVec = scA m0 + BitVec.ofNat 64 139264 := by
    rw [hcs2 .X29 rfl, Match.reg_eq (matchM hn ho.mid.fr) hm1 (r := .X29) rfl rfl]; exact ho.x29
  rw [show k + NativeRustcVmArm.Vm.VerifyKeccak.b42Offset + b42.length = k + NativeRustcVmArm.Vm.VerifyKeccak.b43Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyKeccak.b42_next]]
  refine failBranch hp hn (b43_in_code.trans hp.1 (by simp [b43])) run_b43 hmid2 rfl rfl
    (by decide) (by decide) (b := ((readScalar.run s1).map (·.1)).isSome)
    (cond4 (o := 2608) (r := (readScalar.run s1).map (·.1)) hv) (fun hf ↦ ?_)
    fun ht m3 hmid3 hd3 hcs3 ↦ ?_
  · cases hr : readScalar.run s1 with
    | none => rw [ho.run, afterOpen1_none hr]
    | some _ => rw [hr] at hf; cases hf
  · obtain ⟨⟨w, s2⟩, hr⟩ : ∃ q, readScalar.run s1 = some q := by
      cases hq : readScalar.run s1 with
      | none => rw [hq] at ht; cases ht
      | some q => exact ⟨q, rfl⟩
    rw [hr] at hv hnx
    rw [show k + NativeRustcVmArm.Vm.VerifyKeccak.b43Offset + b43.length = k + NativeRustcVmArm.Vm.VerifyKeccak.b44Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyKeccak.b43_next]]
    refine cont m3 s2 w ⟨hmid3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ho.psz, ho.slsz, ?_,
      ho.wsz, ?_, ?_, ?_⟩
    · rw [hcs3 .X29 rfl]; exact x29
    · rw [hcs3 .X28 rfl]; exact x28
    · rw [hd3]; exact hc.word hn (by decide) (by decide) (by decide) w96
    · rw [hd3]; exact T.word hn (by decide) (by decide) (by decide) ho.w56
    · rw [hd3]; exact T.word hn (by decide) (by decide) (by decide) ho.w80
    · rw [hd3]; exact T.word hn (by decide) (by decide) (by decide) ho.w64
    · rw [hd3]; exact hnx w s2 rfl
    · rw [hd3]; exact hcl2
    · rw [hd3]; exact T.claim hn (by decide) (by decide) (by decide) ho.claim
    · rw [hd3]; exact T.wts hn (by decide) (by decide) (by decide) (by decide) ho.wts
    · rw [hd3]
      exact T.ews hn (by decide) (o := 2512) (k := 96) (by decide) (by decide)
        (by simp [Array.length_toList, ho.slsz]) ho.slot
    · rw [hd3]
      exact T.ewsOut hn (by decide) (by decide) (i := 1) (o := 140288) (k := 1024) (by decide)
        (by decide) (by decide) (by decide) (by simp [Array.length_toList, ho.wsz]) ho.rows
    · rw [hd3]; exact hv
    · rw [ho.run, afterOpen1_some hr]

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
