module

public import NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.Open2
public import NativeRustcVm.Sumcheck.RoundPoly

/-!
# `verify_keccak`: the slices

`b59`: the second opening's value into X25, X22; `read_scalars(t, out.slices, 64)`; `b60`: its
verdict. At `b61` (`AtY`): the slices at the `KeccakOutW`'s.
-/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVm.Transcript NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt)

@[expose] public section

/-- **After the slices** (`b61`). -/
structure AtY [Labels] (a : NativeRustcVm.Region) (s : TState) (cs : Array ColumnClaimW)
    (inst output : Array EW) (m0 m : MachineData) (s' s3 : TState) (cj : KeccakClaimW)
    (outs : Array ColumnClaimW) (low sl ws : Array EW) (v : EW) (xs : Array EW) : Prop where
  fr : VFr m0 m
  x22 : m.regs.getXReg .X22 = v.c1
  x25 : m.regs.getXReg .X25 = v.c0
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 1264
  x24 : (m.regs.getXReg .X24).toNat = cj.point.size
  w80 : NativeRustcVm.WordAt m.dmem (loc m0 80) (UInt64.ofBitVec (scA m0 + BitVec.ofNat 64 140288))
  x20 : (m.regs.getXReg .X20).toBitVec = oA m0
  pk : NativeRustcVm.WordAt m.dmem (loc m0 104) (packW m0)
  ts : TStateAt m.dmem (tA m0) a s3
  cls : NativeRustcVm.Layout.ClaimsWAt m.dmem (clA m0) (cs ++ outs)
  claim : ClaimAt m.dmem (loc m0 976) cj
  psz : cj.point.size = inst.size - 4 + 1
  lowsz : low.size = 4
  lowv : NativeRustcVm.EWsAt m.dmem (loc m0 3192) low.toList
  slsz : sl.size = 6
  slot : NativeRustcVm.EWsAt m.dmem (loc m0 2512) sl.toList
  wsz : ws.size = 64
  rows : NativeRustcVm.EWsAt m.dmem (scA m0 + BitVec.ofNat 64 140288) ws.toList
  xsz : xs.size = 64
  slices : NativeRustcVm.EWsAt m.dmem (oA m0 + BitVec.ofNat 64 584) xs.toList
  rs : (readScalars 64).run s' = some (xs, s3)
  run : run0 s inst output m0 = (afterOpen2 m0.regs.X1.toNat cj outs low sl ws v).run s'

/-- The registers `b60` keeps. -/
def f1L : List XReg := [.X20, .X22, .X23, .X24, .X25]

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {cs : Array ColumnClaimW}
  {inst output : Array EW} {m0 : MachineData}

/-- **The slices** (`b59`, `b60`). -/
theorem stepFin1 (hp : Placed code k) (h : P0 a s cs inst output m0) (hn : Nums a inst m0)
    (hrss : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s)
      (ReadScalarsPost a s))
    {m : MachineData} {s1 : TState} {cj : KeccakClaimW} {outs : Array ColumnClaimW}
    {low sl ws : Array EW} {v : EW} (hv : AtV a s cs inst output m0 m s1 cj outs low sl ws v)
    (cont : ∀ m' s3 xs, AtY a s cs inst output m0 m' s1 s3 cj outs low sl ws v xs →
      Eventually (step1 Host.exe) (Goal a s cs inst output m0) ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.VerifyKeccak.b61Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s cs inst output m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyKeccak.b59Offset)⟩ := by
  have hrarg : (⟨m0.regs.SP.toBitVec, 8⟩ : NativeRustcVm.Region) ∈ rsOf a inst m0 := by simp [rsOf]
  obtain ⟨ham, haw⟩ := Areas.ok h.areas (.inr hrarg)
  have haf : loc m0 3376 = m0.regs.SP.toBitVec := base_add_eq
  have harg : NativeRustcVm.WordAt m.dmem (loc m0 3376)
      (NativeRustcVm.wordOf m0.dmem m0.regs.SP.toBitVec) := by
    rw [haf]
    refine bytes_m0 hn hv.fr (NativeRustcVm.wordAt_of_mapped ham)
      (by rwa [NativeRustcVm.length_wordBytes]) (.inr le_rfl) fun q hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes]
    have aux (w : NativeRustcVm.Region) (hw : w ∈ wsOf m0) (hq : InRange w.addr w.size q) :
        q.toNat < m0.regs.SP.toNat ∨ m0.regs.SP.toNat + 8 ≤ q.toNat := by
      have hA := Areas.apart_rs h.areas hw hrarg
      have hN := inR_nat (Areas.ok h.areas (.inl hw)).2 hq
      change Apart w.addr w.size m0.regs.SP.toBitVec 8 at hA
      unfold Apart at hA
      rw [UInt64.toNat_toBitVec] at hA
      change w.addr.toNat ≤ q.toNat ∧ q.toNat < w.addr.toNat + w.size at hN
      omega
    rcases hq with hq | hq | hq | hq | hq
    · exact aux ⟨tA m0, tstateBytes⟩ (by simp [wsOf]) hq
    · exact aux ⟨scA m0, NativeRustcVm.KeccakGkr.scratchBytes⟩ (by simp [wsOf]) hq
    · exact aux ⟨clA m0, NativeRustcVm.Layout.claimsBytes⟩ (by simp [wsOf]) hq
    · exact aux ⟨oA m0, NativeRustcVm.KeccakGkr.outBytes⟩ (by simp [wsOf]) hq
    · exact aux ⟨sdA m0, NativeRustcVm.Field.scaledBytes⟩ (by simp [wsOf]) hq
  let e := Env.ofMachine m [(fb m0, 3384)]
  have ewf : e.WF := NativeRustcVmArm.Arrays.wf_one
    (NativeRustcVm.mapped_append_iff (n := 3376) (m := 8).mpr
      ⟨Mapped.kept' (frame_mapped hn.stk (by decide)) hv.fr.kept,
        by change Mapped m.dmem (loc m0 3376) 8; rw [haf]; exact Mapped.kept' ham hv.fr.kept⟩)
    (by
      unfold NoWrap
      rw [base_toNat (by have := hn.hN; omega)]
      have := hn.hN
      change m0.regs.SP.toNat + 8 ≤ 2 ^ 64 at haw
      omega)
  have hmA : Match e argS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hn.stk (by decide) (by decide), trivial⟩
      (by rw [hv.fr.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  have hin := b59_in_code.trans hp.1 (by simp [b59])
  refine exec_at
    (List.IsInfixAt.trans (⟨b59.drop 1, (List.take_append_drop 1 b59).symm⟩ :
      (b59.take 1).IsInfixAt b59 0) hin (by simp [b59])) run_b59a ewf rfl hmA
    fun st0 hm0 hpc0 ↦ ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq ewf rfl
  have hfr0 : VFr m0 st0.data := hv.fr.ofBlock hmA hm0 ewf rfl rfl rfl (by simp)
  have hwf := envM_wf hn hfr0
  have hout : (st0.data.regs.getXReg .X20).toBitVec = oA m0 := by
    rw [hm0.regs .X20 _ rfl]
    exact Sumcheck.load_word (env := e) (r := 0) (off := 3376) harg
  have keep (r : XReg) (hr : r ∈ [.X19, .X23, .X24]) :
      st0.data.regs.getXReg r = m.regs.getXReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Match.reg_eq hmA hm0 rfl rfl
  have hlen : (b59.take 1).length = 1 := rfl
  have hpc : st0.pc = Host.addrOf (k + b59Offset + 1) := by
    simpa only [PcOk, Nat.add_zero, hlen] using hpc0
  have hstate : st0 = ⟨st0.data, Host.addrOf (k + b59Offset + 1)⟩ := by
    rw [← hpc]
  rw [hstate]
  have hN := hn.hN
  have ev := hv.val.2
  rw [show off (loc m0 3256) 8 = loc m0 3264 from loc_add m0 3256 8] at ev
  have ec := load_ew (env := envM m0 st0.data) (r := 0) (o := 3264) (by
    change NativeRustcVm.EWAt st0.data.dmem (loc m0 3264) v
    rwa [hd0])
  have hrsS : readScalarsStack = 608 := rfl
  refine callC hn
    (List.IsInfixAt.trans (⟨[], List.append_nil _⟩ : (b59.drop 1).IsInfixAt b59 1)
      hin (by simp [b59])) run_b59b hfr0 (matchM hn hfr0) hwf rfl
    (Lb := []) (L := []) (O := [(3, 584, 1608), (0, 0, 688)]) (lo := 0) (n := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (hrss a s1) (fun st hm1 hfr1 ↦ ?_)
    (fun st m' hm1 hfr1 hq ↦ ?_) fun st m2 hm1 hfr1 hq hfr2 hcs hb hc hkt ↦ ?_
  all_goals
    have hd : st.dmem = m.dmem := (hm1.dmem_eq hwf rfl).trans hd0
    have e0 : st.regs.X0 = m0.regs.X0 := (reg_of hm1 (r := .X0)
        (v := .reg .X19) rfl rfl).trans ((keep .X19 (by simp)).trans hv.x19)
    have e1 : st.regs.X1.toBitVec = oA m0 + BitVec.ofNat 64 584 :=
      reg_add hm1 (x := .X1) (y := .X20) rfl hout
    have e2 : st.regs.X2.toNat = 64 := by
      rw [show st.regs.X2 = (64 : UInt64) from reg_of hm1 (r := .X2) (v := .lit 64) rfl rfl]; rfl
  · refine ⟨stackOk_of hn hfr1 (by decide), rcAt_of h hn hfr1 (by decide), ?_, ?_, ?_⟩
    · rw [e0, hd]; exact hv.ts
    · rw [e0]; exact tok_of hn hfr1 (by decide)
    · rw [e0, e1, e2]
      have hoN := oN hn (o := 584) (by decide)
      have htxo : m0.regs.X0.toBitVec.toNat + 688 ≤ (oA m0).toNat ∨
          (oA m0).toNat + 1608 ≤ m0.regs.X0.toBitVec.toNat := hn.txo
      refine ⟨mapped_of (ok_out h) hfr1 (by decide), ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try unfold NoWrap) <;> (try unfold Apart) <;> (try rw [sb_toNat hn.hN hfr1
            (by decide)]) <;> rw [hoN]
      · have := hn.oW; omega
      · obtain h1 | h1 := htxo <;> simp only [tstateBytes] <;> omega
      · obtain h1 | h1 := hn.o_w <;> omega
      · obtain h1 | h1 := hn.oS <;> omega
      · obtain h1 | h1 := hn.o_rc <;> omega
  · obtain ⟨-, -, -, hs, hsv⟩ := hq
    refine ⟨NativeRustcVm.SameOutside.mono hs fun q hq ↦ ?_, hsv⟩
    rw [e1, e2, e0] at hq
    rcases hq with hq | hq | hq
    · exact ws_ob hn (i := 3) (o := 584) (n := 1024) (by decide) (by decide) (by decide)
        (by decide) hq
    · exact ws_ob0 hn (i := 0) (n := 688) (by decide) (by decide) (by decide) (by decide) hq
    · exact ws_stk hn hfr1 (by decide) hq
  · obtain ⟨hx, hxs, hnx, -, -⟩ := hq
    rw [e2] at hx hxs hnx
    rw [e1] at hxs
    rw [e0] at hnx
    have hb' : Chg m0 [] [] m.dmem st.dmem := hd0 ▸ hb
    have hT := hb'.trans hc
    have hk : ∀ r ∈ f1L, m2.regs.getXReg r = st.regs.getXReg r := fun r hr ↦ hcs r (by
      simp only [f1L, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
    have x22 : m2.regs.getXReg .X22 = v.c1 := by
      rw [hk .X22 (by simp [f1L])]; exact reg_of hm1 (r := .X22) (v := .load 0 3272 8) rfl ec.2
    have x25 : m2.regs.getXReg .X25 = v.c0 := by
      rw [hk .X25 (by simp [f1L])]; exact reg_of hm1 (r := .X25) (v := .load 0 3264 8) rfl ec.1
    have x23 : (m2.regs.getXReg .X23).toBitVec = loc m0 1264 := by
      rw [hk .X23 (by simp [f1L]), Match.reg_eq (matchM hn hfr0) hm1 (r := .X23) rfl rfl,
        keep .X23 (by simp)]
      exact hv.x23
    have x24 : (m2.regs.getXReg .X24).toNat = cj.point.size := by
      rw [hk .X24 (by simp [f1L]), Match.reg_eq (matchM hn hfr0) hm1 (r := .X24) rfl rfl,
        keep .X24 (by simp)]
      exact hv.x24
    have x20 : (m2.regs.getXReg .X20).toBitVec = oA m0 := by
      rw [hk .X20 (by simp [f1L]), Match.reg_eq (matchM hn hfr0) hm1 (r := .X20) rfl rfl]
      exact hout
    rw [show (k + b59Offset + 1) + (b59.drop 1).length = k + b60Offset by
      rw [Nat.add_assoc (k + b59Offset), show 1 + (b59.drop 1).length = b59.length from rfl,
        Nat.add_assoc, b59_next]]
    refine failBranchF hp hn (b60_in_code.trans hp.1 (by simp [b60])) run_b60 hfr2 rfl rfl
      (L := f1L) (by decide) (b := ((readScalars 64).run s1).isSome)
      (condX0 (by rw [Env.ofMachine_regs, gx0, hx])) (fun hf ↦ ?_) fun ht m3 hfr3 hd3 hk3 ↦ ?_
    · cases hr : (readScalars 64).run s1 with
      | none => rw [hv.run, afterOpen2_none hr]
      | some _ => rw [hr] at hf; cases hf
    · obtain ⟨⟨xs, s3⟩, hr⟩ : ∃ q, (readScalars 64).run s1 = some q := by
        cases hq : (readScalars 64).run s1 with
        | none => rw [hq] at ht; cases ht
        | some q => exact ⟨q, rfl⟩
      have hxsz : xs.size = 64 := NativeRustcVm.Sumcheck.readScalars_size hr
      rw [show k + NativeRustcVmArm.Vm.VerifyKeccak.b60Offset + b60.length = k + NativeRustcVmArm.Vm.VerifyKeccak.b61Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyKeccak.b60_next]]
      refine cont m3 s3 xs ⟨hfr3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv.psz, hv.lowsz, ?_,
        hv.slsz, ?_, hv.wsz, ?_, hxsz, ?_, hr, hv.run⟩
      · rw [hk3 .X22 (by simp [f1L])]; exact x22
      · rw [hk3 .X25 (by simp [f1L])]; exact x25
      · rw [hk3 .X23 (by simp [f1L])]; exact x23
      · rw [hk3 .X24 (by simp [f1L])]; exact x24
      · rw [hd3]; exact hT.word hn (by decide) (by decide) (by decide) hv.w80
      · rw [hk3 .X20 (by simp [f1L])]; exact x20
      all_goals rw [hd3]
      · exact hT.word hn (by decide) (by decide) (by decide) hv.pk

      · exact hnx xs s3 hr
      · exact hT.cls hn (by decide) (by decide) (by decide) hv.cls
      · exact hT.claim hn (by decide) (by decide) (by decide) hv.claim
      · exact hT.ews hn (by decide) (o := 3192) (k := 64) (by decide) (by decide)
          (by simp [Array.length_toList, hv.lowsz]) hv.lowv
      · exact hT.ews hn (by decide) (o := 2512) (k := 96) (by decide) (by decide)
          (by simp [Array.length_toList, hv.slsz]) hv.slot
      · exact hT.ewsOut hn (by decide) (by decide) (i := 1) (o := 140288) (k := 1024)
          (by decide) (by decide) (by decide) (by decide)
          (by simp [Array.length_toList, hv.wsz]) hv.rows
      · exact hxs xs s3 hr

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
