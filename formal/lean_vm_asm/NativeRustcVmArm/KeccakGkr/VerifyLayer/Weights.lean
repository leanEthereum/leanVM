module

public import NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.LinearTranspose.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.WeightsB
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.FrontG
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.FrontF

/-!
# `verify_layer`: the weights loop

The `Scaled` is filled with `β` at `b52`, then the pointers and counter are set at `b53`.
From `WHead` at `b58`, each of the 1600 iterations runs `phaseA` then `phaseB` (`wloop`).
After the last one, the tail transposes the weights.
-/

namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (Region)
open NativeRustcVm.Field (scaledBytes)
open NativeRustcVm.Transcript (tstateBytes TStateAt)

public section

theorem layerWeights_size (eq : Array EW) (beta : EW) : (layerWeights eq beta).size = 1600 := by
  rw [layerWeights, Array.size_map, Array.size_range]
  rfl

/-- **The layer's weights in memory**, from each one's. -/
theorem lw_ewsAt {m0 : MachineData} {eq : Array EW} {beta : EW} {d : DataMem}
    (h : ∀ i < 1600, NativeRustcVm.EWAt d (sA m0 + BitVec.ofNat 64 (51200 + 16 * i))
      (lwF eq beta i)) :
    NativeRustcVm.EWsAt d (sA m0 + BitVec.ofNat 64 51200) (layerWeights eq beta).toList := by
  rw [NativeRustcVm.ewsAt_iff]
  intro i hi
  have hi' : i < 1600 := by
    rw [Array.length_toList, layerWeights_size] at hi
    exact hi
  rw [NativeRustcVm.addr_add_add]
  have e : (layerWeights eq beta).toList[i] = lwF eq beta i := by
    simp [layerWeights, lwF]
  rw [e]
  exact h i hi'

variable [Host] {k : Nat} {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
  {s' : TState} {t0 t1 t2 beta : EW} {mu point eq : Array EW}

/-- **The loop from head `j`**, by induction on the weights left. -/
theorem wloop (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (hlt : ∀ ws, Spec (label NativeRustcVmArm.Vm.LinearTranspose.entryLabel) (LinearTransposePre ws) (LinearTransposePost ws))
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsm : Spec (label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hext : Spec (label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hps : point.size ≤ 30) (heq : eq.size = 2048)
    (hrun : runL s c m0 = some (⟨t0 + beta * (t1 + beta * t2), mu, point,
      keccakLinearTranspose (layerWeights eq beta)⟩, s')) :
    ∀ n j (st : MachineState), 1600 - j = n → WHead k m0 a s' t0 t1 t2 beta mu point eq j st →
      Eventually (step1 Host.exe) (Goal a s c m0) st := by
  intro n
  induction n with
  | zero =>
    intro j st hn hh
    have := hh.lt
    omega
  | succ n ih =>
    intro j st hn hh
    refine phaseA hp hpre hsm hps heq hh fun st1 hpc1 hmid h0 h1 ↦ ?_
    refine phaseB hp hpre hsm hps heq hpc1 hmid h0 h1
      (fun st2 _ hh2 ↦ ih (j + 1) st2 (by omega) hh2) ?_
    intro st2 _ hpc2 hb2 hmem
    exact tail hp hpre hlt hmul hmemcpy hext hpc2 hb2 hrun hmem.fw hps
      (layerWeights_size eq beta) (lw_ewsAt hmem.lw) hmem.mu hmem.pt hmem.ts

/-- Fill the `Scaled`, initialize the loop's pointers, and run the weights loop. -/
theorem weights_run (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (hlt : ∀ ws, Spec (label NativeRustcVmArm.Vm.LinearTranspose.entryLabel) (LinearTransposePre ws) (LinearTransposePost ws))
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hfill : Spec (label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost)
    (hsm : Spec (label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hext : Spec (label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.VerifyLayer.b52Offset))
    (h : AtLoop m0 a s c t0 t1 t2 beta mu point eq s' st.data) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have g := geo_of hpre
  have hS := pre_stack hpre
  have hW := wf_fr hpre (FB.body hpre h.fb)
  have hM := match_fr hpre (FB.body hpre h.fb)
  refine exec_at (blk hp b52_in_code (by simp [b52])) e52 hW hpc hM fun st1 hm1 hpc1 ↦ ?_
  have hb1 := fb_blkW hpre h.fb hm1 hW rfl (by decide)
  have x0 : st1.data.regs.X0.toBitVec = dA m0 :=
    (congrArg UInt64.toBitVec (reg_of hm1 (r := .X0) (r' := .X19) rfl)).trans h.x19
  have x1 : st1.data.regs.X1 = beta.c0 := (reg_of hm1 (r := .X1) (r' := .X0) rfl).trans h.x0
  have x2 : st1.data.regs.X2 = beta.c1 := (reg_of hm1 (r := .X2) (r' := .X1) rfl).trans h.x1
  have p28 : st1.data.regs.X28.toBitVec = eqA m0 :=
    (congrArg UInt64.toBitVec (reg_of hm1 (r := .X28) (r' := .X28) rfl)).trans h.x28
  have hbound : 2032 + scaledFillStack ≤ verifyLayerStack := by decide
  have hsmall : scaledFillStack ≤ 1616 := by decide
  have hsc : ScaledFillPre st1.data := by
    refine ⟨hb1.stackOk hS rfl hbound, ?_, ?_⟩
    · rw [x0]; exact readable_d hpre hb1
    · rw [x0]; exact offStack_d hpre hb1 hsmall
  refine call_then hpc1 hfill hsc fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hscaled, hs, hsv⟩ := hpost
  rw [x0, x1, x2] at hscaled
  rw [Changes, x0] at hs
  rw [Nat.add_assoc, b52_next] at hpc2
  have hs' : SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      InRange (stackBelow st1.data scaledFillStack) scaledFillStack q ∨
        InRange (dA m0) scaledBytes q) := fun q hq ↦ hs q fun hq' ↦ hq (hq'.elim Or.inr Or.inl)
  have hb2 := hb1.call hS.2.1 hbound (by decide) slots_le
    (fun _ hq ↦ Or.inr (Or.inr hq)) (fouts_not_frame hpre) hsv hs'
  have hfr := same_frame g hb1.sp hsmall hs' fun j hj hq ↦
    d_not_frame g hq (loc_in j hj)
  have hskr := scr_same hpre hb1.sp hsmall hs' (o := 107520) (n := 32768)
    (by decide) (by decide) fun j hj ↦ by
      have := g.hs; have := g.hd; have := g.hsd
      rw [NativeRustcVm.addr_add_add]
      exact notIn (by rw [NativeRustcVm.Field.scaledBytes_val]; omega) (by omega)
        (by rw [NativeRustcVm.Field.scaledBytes_val]; omega)
  have hf0 : Bus.FrameWords st1.data.dmem (base m0 2032) (tailWords0 m0 t0 t1 t2 point.size) :=
    fw_blk hm1 hW [120, 80, 16, 32, 40, 48, 56, 64, 136, 72, 24] rfl (by decide) h.fw
  have w144 := Bus.wordAt_write (r := 0) (o := 144) hm1 rfl (by decide) (v := .reg .X0)
    (by decide +kernel)
  have w128 := Bus.wordAt_write (r := 0) (o := 128) hm1 rfl (by decide) (v := .reg .X1)
    (by decide +kernel)
  rw [ev_regU, UInt64.ofBitVec_toBitVec, show st.data.regs.getXReg .X0 = beta.c0 from h.x0] at w144
  rw [ev_regU, UInt64.ofBitVec_toBitVec, show st.data.regs.getXReg .X1 = beta.c1 from h.x1] at w128
  have hw1 : Bus.FrameWords st1.data.dmem (base m0 2032) (tailWords m0 t0 t1 t2 beta point.size) := by
    intro p hp
    rw [tailWords, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hf0 p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact w144
      · exact w128
  have hw2 := FrameWords.of_same hw1 hfr (tailWords_le _ _ _ _ _ _)
  have f88 := same_word (same_word h.f88 (same_blk hm1 hW (o' := 88) (n' := 8)
    (by decide) (by decide))) (hfr.sub (o := 88) (k := 8) (by decide))
  have f96 := same_word (same_word h.f96 (same_blk hm1 hW (o' := 96) (n' := 8)
    (by decide) (by decide))) (hfr.sub (o := 96) (k := 8) (by decide))
  have mu2 := NativeRustcVm.Layout.BufEWAt.of_same
    (NativeRustcVm.Layout.BufEWAt.of_same h.hmu (same_blk hm1 hW (o' := 968) (n' := 264)
      (by decide) (by decide)) (by decide)) (hfr.sub (o := 968) (k := 264) (by decide)) (by decide)
  have psize : 16 * point.toList.length ≤ 480 := by rw [Array.length_toList]; have := h.hps; omega
  have esize : 16 * eq.toList.length ≤ 32768 := by rw [Array.length_toList, h.heq]
  have pt2 := ewsAt_same
    (ewsAt_same h.hpt (same_blk hm1 hW (o' := 1232) (n' := 480) (by decide) (by decide)) psize)
    (hfr.sub (o := 1232) (k := 480) (by decide)) psize
  have eq2 := ewsAt_same (ewsAt_same h.heqw
    (scr_blk hpre hm1 hW (by decide) (o := 107520) (n := 32768) (by decide) (by decide))
    esize) hskr esize
  have ts2 := ts_call hpre hb1.sp hsmall hs' hsv.2.2 (fun _ ↦ d_miss hpre)
    (ts_frame hpre hm1 hW (by decide) h.ts)
  have wm : WMem m0 a s' t0 t1 t2 beta mu point eq 0 st2.data.dmem :=
    ⟨hw2, f88, hscaled, mu2, pt2, ts2, eq2, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have hW2 := wf_fr hpre (FB.body hpre hb2)
  refine exec_at (blk hp b53_in_code (by simp [b53])) e53 hW2 hpc2
    (match_fr hpre (FB.body hpre hb2)) fun st3 hm3 hpc3 ↦ ?_
  have hb3 := fb_blkW hpre hb2 hm3 hW2 rfl (by decide)
  have hd3 := hm3.dmem_eq hW2 rfl
  have h80 := FrameWords.get hw2 (o := 80)
    (v := UInt64.ofBitVec (sA m0 + BitVec.ofNat 64 51200)) (by simp [tailWords, tailWords0])
  have h20 := fw_reg (r := .X20) hm3 rfl h80
  have h21 : st3.data.regs.X21.toBitVec = sA m0 + BitVec.ofNat 64 51208 := by
    have hld := fw_load (env := Env.ofMachine st2.data [(base m0 2032, 2032)]) rfl h80
    show (st3.data.regs.getXReg .X21).toBitVec = _
    rw [hm3.regs .X21 _ rfl, ev_bin, ev_load, hld, ev_lit, UInt64.toBitVec_ofBitVec]
    simp only [BinOp.apply, low_W64, ext_W64, NativeRustcVm.addr_add_add, Nat.reduceAdd]
  refine wloop hp hpre hlt hmul hsm hmemcpy hext h.hps h.heq h.run 1600 0 st3 rfl
    ⟨by decide, hpc3.trans (label30 hp), FB.body hpre hb3, ?_, ?_, ?_, h21,
      ?_, ?_, hd3.symm ▸ wm, hd3.symm ▸ f96⟩
  · exact congrArg BitVec.toNat (hm3.regs .X19 _ rfl)
  · exact congrArg BitVec.toNat (hm3.regs .X23 _ rfl)
  · exact congrArg UInt64.toBitVec h20
  · exact hm3.regs .X26 _ rfl
  · exact (congrArg UInt64.toBitVec ((reg_of hm3 (r := .X28) (r' := .X28) rfl).trans
      (hsv.1 .X28 rfl))).trans p28

end

end NativeRustcVmArm.KeccakGkr.VerifyLayer
