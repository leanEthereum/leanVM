/-
  Rv64mc.Proof.Bus.BusBalW.Tail.Res

  The values `verify_bus_balance`'s (index 48) result holds after its stores (instructions 843 to 885,
  `BusBalT.OkMem`): the five vectors' headers copied from the frame into the result, their buffers in the heap
  kept (the stores lie at or above the stack's limit), so `ResV`'s values are the result's (`res_at`); the
  transcript kept (`tr_ok`); the spec's `Post` at the mirror's `some (r, tc)` (`post_ok`).

  ## Main results

  * `hk_of`, `vecAt_mv`, `lvec_mv`, `claim_keep`, `lform_keep`, `formsAt_keep`, `res_at`, `okm_get`, `tr_ok`,
    `post_ok`
-/

import Rv64mc.Proof.Bus.BusBalW.FDefs
import Rv64mc.Proof.Bus.BusBalT.Ok
import Rv64mc.Proof.Layout.FormInKeep

namespace Rv64mc.Proof.Bus.BusBalW.Tail

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM OkMem ok_lo rd_r0 rd_0r rd_rf rd_rf0)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecCap_eq vecLen_eq)
open Rv64mc.Spec.Bus

variable {env : Env} {M Y : MachineState}

/-- `NEXT` kept by a memory agreeing below the stack's limit. -/
theorem next_eq (hlo : ∀ b : Word, b.toNat < env.stackLimit.toNat → Y.getMem b = M.getMem b) :
    env.next Y = env.next M :=
  hlo _ (by have := env.layout; omega)

/-- **The heap kept** by a memory agreeing below the stack's limit. -/
theorem hk_of (hlo : ∀ b : Word, b.toNat < env.stackLimit.toNat → Y.getMem b = M.getMem b)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) : HeapKept env M Y :=
  ⟨by rw [next_eq hlo], fun b hb => hlo b (by have := env.layout; omega)⟩

/-- **A vector's header moved** from `src` in `M` to `dst` in `Y`. -/
theorem vecAt_mv {α : Type} {El : MachineState → Word → List α → Prop} {src dst ptr : Word} {cap : Nat}
    {xs : List α} (h : VecAt El M src ptr cap xs) (h0 : Y.getMem dst = M.getMem src)
    (h8 : Y.getMem (dst + 8#64) = M.getMem (src + 8#64)) (h16 : Y.getMem (dst + 16#64) = M.getMem (src + 16#64))
    (he : El M ptr xs → El Y ptr xs) : VecAt El Y dst ptr cap xs :=
  ⟨by rw [vecPtr_eq, h8, ← vecPtr_eq]; exact h.ptr_eq, by rw [vecCap_eq, h0, ← vecCap_eq]; exact h.cap_eq,
    by rw [vecLen_eq, h16, ← vecLen_eq]; exact h.len_eq, h.len_le, h.cap_lt, he h.elems⟩

/-- **A live vector moved**, its elements kept. -/
theorem lvec_mv {α : Type} {size : Nat} {El : MachineState → Word → List α → Prop} {src dst : Word}
    {xs : List α}
    (hk : HeapKept env M Y) (h : LiveVecAt env size El M src xs) (h0 : Y.getMem dst = M.getMem src)
    (h8 : Y.getMem (dst + 8#64) = M.getMem (src + 8#64)) (h16 : Y.getMem (dst + 16#64) = M.getMem (src + 16#64))
    (he : ∀ ptr, env.Live M ptr (size * xs.length) → El M ptr xs → El Y ptr xs) :
    LiveVecAt env size El Y dst xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  exact ⟨ptr, cap, vecAt_mv hv h0 h8 h16 (he ptr hl), hk.live hl⟩

/-- A word `o` bytes into a live object of `n` bytes, as a number. -/
theorem live_off {a : Word} {n o : Nat} (hl : env.Live M a n) (ho : o < n) :
    (a + BitVec.ofNat 64 o).toNat < (env.next M).toNat := by
  unfold Env.Live at hl
  have := (env.next M).isLt
  rw [toNat_add_ofNat (by omega)]; omega

/-- **A column claim kept** with the heap. -/
theorem claim_keep {a : Word} {c : ColumnClaim} (hk : HeapKept env M Y) (h : ColumnClaimAt env M a c)
    (hl : env.Live M a 48) : ColumnClaimAt env Y a c := by
  have w : ∀ o, o < 48 → Y.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) :=
    fun o ho => hk.2 _ (live_off hl ho)
  obtain ⟨hcol, hlt, ⟨cap, hv⟩, hlv, hv0, hv1⟩ := h
  have hp : vecPtr Y (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) =
      vecPtr M (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) := by
    simp only [vecPtr, Layouts.Vec.ptr, Layouts.ColumnClaim.point, BitVec.add_zero]
    simpa using w 8 (by decide)
  refine ⟨by rw [← hcol]; exact w 24 (by decide), hlt, ⟨cap, ?_⟩, by rw [hp]; exact hk.live hlv, ?_, ?_⟩
  · rw [hp]
    refine vecAt_mv hv ?_ ?_ ?_ fun he => keepEList hk he (by rw [← hv.ptr_eq]; simpa using hlv) <;>
      simp only [Layouts.ColumnClaim.point, BitVec.add_zero]
    · simpa using w 0 (by decide)
    · simpa using w 8 (by decide)
    · simpa using w 16 (by decide)
  · rw [← hv0]
    simpa only [Layouts.E.c0, Layouts.ColumnClaim.value, BitVec.add_zero] using w 32 (by decide)
  · rw [← hv1]
    simp only [Layouts.E.c1, Layouts.ColumnClaim.value, BitVec.add_assoc]
    exact w 40 (by decide)

/-- **A live `Form` kept** with the heap, `NEXT` unchanged. -/
theorem lform_keep {a : Word} {f : Form} (hk : HeapKept env M Y) (hn : env.next Y = env.next M)
    (h : LiveFormAt env M a f) (hl : env.Live M a 24) : LiveFormAt env Y a f := by
  unfold LiveFormAt at *
  rw [hn]
  exact Layout.FormInKeep.formIn_keep h (fun j hj => hk.2 _ (live_off hl (by omega))) fun b _ hb => hk.2 b hb

/-- **A `Vec<Form>` kept** with the heap, `NEXT` unchanged. -/
theorem formsAt_keep {a : Word} {fs : List Form} (hk : HeapKept env M Y) (hn : env.next Y = env.next M)
    (h : FormsAt env M a fs) (hl : env.Live M a 24) : FormsAt env Y a fs :=
  LiveVecAt.keep hk h hl fun _ hlp hA k hk' => lform_keep hk hn (hA k hk') (ArrayAt.live_elem hlp hk')

/-- A read normalized to literal offsets. -/
local macro "nrm " h:term : tactic => `(tactic| simpa only [BitVec.add_assoc, BitVec.reduceAdd] using $h)

/-- **The result's five vectors** from `ResV`'s, their headers copied into the result's fifteen words. -/
theorem res_at {top x : Word} {r : Model.BusResultRust} (hk : HeapKept env M Y) (hn : env.next Y = env.next M)
    (hRV : ResV env top M r)
    (hVO : VecOk env M (M.getMem (top + 18446744073709550680#64)) (M.getMem (top + 18446744073709550704#64))
      (M.getMem (top + 18446744073709550696#64)))
    (r0 : Y.getMem x = M.getMem (top + 18446744073709550968#64))
    (r8 : Y.getMem (x + 8#64) = M.getMem (top + 18446744073709550976#64))
    (r16 : Y.getMem (x + 16#64) = M.getMem (top + 18446744073709550984#64))
    (r24 : Y.getMem (x + 24#64) = M.getMem (top + 18446744073709551040#64))
    (r32 : Y.getMem (x + 32#64) = M.getMem (top + 18446744073709551048#64))
    (r40 : Y.getMem (x + 40#64) = M.getMem (top + 18446744073709551056#64))
    (r48 : Y.getMem (x + 48#64) = M.getMem (top + 18446744073709550680#64))
    (r56 : Y.getMem (x + 56#64) = M.getMem (top + 18446744073709550704#64))
    (r64 : Y.getMem (x + 64#64) = M.getMem (top + 18446744073709550696#64))
    (r72 : Y.getMem (x + 72#64) = M.getMem (top + 18446744073709551128#64))
    (r80 : Y.getMem (x + 80#64) = M.getMem (top + 18446744073709551136#64))
    (r88 : Y.getMem (x + 88#64) = M.getMem (top + 18446744073709551144#64))
    (r96 : Y.getMem (x + 96#64) = M.getMem (top + 18446744073709551104#64))
    (r104 : Y.getMem (x + 104#64) = M.getMem (top + 18446744073709551112#64))
    (r112 : Y.getMem (x + 112#64) = M.getMem (top + 18446744073709551120#64)) :
    ResultBusResultAt env Y x (some r) := by
  obtain ⟨hCl, hBp, ⟨hlen, hEl⟩, hLp, hF, hT⟩ := hRV
  have hEv : ∀ {a : Word} {xs : List E}, env.Live M a (Layouts.E.byteSize * (xs.map Model.limbs).length) →
      EListAt M a (xs.map Model.limbs) → EListAt Y a (xs.map Model.limbs) := fun hl he => keepEList hk he hl
  have hcap := r0.trans (vecCap_eq M _).symm
  obtain ⟨ptr0, cap0, hv0, hlc⟩ := hCl
  refine ⟨?_, ?_⟩
  · simp only [Layouts.ResultBusResult.tagOffset, Layouts.ResultBusResult.Err.tag, BitVec.add_zero]
    rw [hcap, hv0.cap_eq]
    have := hv0.cap_lt
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega
  simp only [Layouts.ResultBusResult.Ok.f0, BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Layouts.BusResult.claims, Layouts.BusResult.bytecode_point, Layouts.BusResult.point,
      Layouts.BusResult.forms, Layouts.BusResult.totals, BitVec.add_zero]
  · exact lvec_mv hk ⟨ptr0, cap0, hv0, hlc⟩ r0 (by nrm r8) (by nrm r16) fun _ hlp hA k hk' =>
      claim_keep hk (hA k hk') (ArrayAt.live_elem hlp hk')
  · exact lvec_mv hk hBp r24 (by nrm r32) (by nrm r40) fun _ => hEv
  · obtain ⟨-, hle, hc63⟩ := hVO
    have hl := hEl.1
    simp only [List.length_map, Layouts.E.byteSize] at hl
    have hLp' := hLp
    rw [← List.length_map (f := Model.limbs)] at hLp'
    refine ⟨M.getMem (top + 18446744073709550704#64), (M.getMem (top + 18446744073709550680#64)).toNat,
      ⟨by rw [vecPtr_eq]; nrm r56, by rw [vecCap_eq, r48, BitVec.ofNat_toNat, BitVec.setWidth_eq],
        by rw [vecLen_eq]; nrm r64.trans hlen, ?_, by omega, hEv hLp' hEl⟩, hk.live hLp'⟩
    rw [hlen, BitVec.toNat_ofNat, List.length_map] at hle
    rw [List.length_map]
    omega
  · exact lvec_mv hk hF r72 (by nrm r80) (by nrm r88) fun _ hlp hA k hk' =>
      formsAt_keep hk hn (hA k hk') (ArrayAt.live_elem hlp hk')
  · exact lvec_mv hk hT r96 (by nrm r104) (by nrm r112) fun _ => hEv

/-- A word outside the frame is not a frame slot's. -/
theorem fr_ne {top c b : Word} (ht : 1152 ≤ top.toNat) (hc : 2 ^ 64 - 1152 ≤ c.toNat)
    (h1 : b.toNat < top.toNat - 1152 ∨ top.toNat ≤ b.toNat) : b ≠ top + c := by
  rintro rfl
  have := c.isLt
  rw [BitVec.toNat_add] at h1
  omega

/-- A word outside the result is not one of its words. -/
theorem rs_ne {x b : Word} {k : Nat} (hx : x.toNat + 120 < 2 ^ 64) (hk : k < 120)
    (h2 : b.toNat < x.toNat ∨ x.toNat + 120 ≤ b.toNat) : b ≠ x + BitVec.ofNat 64 k := by
  rintro rfl
  rw [toNat_add_ofNat (by omega)] at h2
  omega

/-- **A word outside the frame and the result** kept by the result's stores. -/
theorem okm_get {top x b : Word} (ht : 1152 ≤ top.toNat) (hx : x.toNat + 120 < 2 ^ 64)
    (h1 : b.toNat < top.toNat - 1152 ∨ top.toNat ≤ b.toNat) (h2 : b.toNat < x.toNat ∨ x.toNat + 120 ≤ b.toNat) :
    (OkMem top x M).getMem b = M.getMem b := by
  have h0 : b ≠ x := fun e => by subst e; omega
  unfold OkMem
  simp (disch := first | exact h0 | exact fr_ne ht (by decide) h1 | exact rs_ne hx (by decide) h2) only
    [MachineState.getMem_setMem_ne]

set_option hygiene false in
/-- Reads in the result through the stores into the frame and the result. -/
local macro "rdr" : tactic => `(tactic| (unfold OkMem; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off, rd_r0, rd_0r,
    rd_rf hS hl ht, rd_rf0 hS ht]))

variable {a : Arg} {ret top : Word} {regs R : Reg → Word} {m : MachineState}

/-- **The transcript kept** by the result's stores: it lies above the frame and apart from the result, its proof
    below `NEXT` or above the frame and apart from the result. -/
theorem tr_ok {tc : Model.TState} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hA : PreA env a regs m) (h2 : regs .x2 = top) (hB : BaseM env ret top regs m M)
    (hT : TranscriptAt env M (regs .x12) tc) : TranscriptAt env (OkMem top (regs .x10) M) (regs .x12) tc := by
  have hS := hC.hS
  have hT12 := hC.hT
  have ht : 1152 ≤ top.toNat := by omega
  have hl := hC.lts (by omega)
  have hlay := env.layout
  have hf := hB.1.1
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hf.2.1
  have hk := hk_of (ok_lo (M := M) hC hlim) hnM
  have hap := hC.apST
  have hapP := hC.apSP
  have hPS := hA.1.2.1
  have hq : M.getMem (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x12) := hB.2.2.2
  unfold Apart at hap hapP
  unfold ProofSafe at hPS
  rw [h2] at hPS
  refine hT.keep (by simp only [Layouts.Transcript.byteSize]; omega) (fun b hb => okm_get ht (by omega) ?_ ?_) ?_ hk
  · unfold InRange at hb; omega
  · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb hap; omega
  · rw [hq]
    rcases hPS with hP | hP
    · exact hk.keeps (by have := hf.1; unfold Env.Live at hP ⊢; omega)
    · intro b hb
      unfold InRange at hb
      simp only [proofAddr, Layouts.Transcript.proof, Layouts.Proof.byteSize] at hb hP hapP
      exact okm_get ht (by omega) (by omega) (by omega)

/-- **The spec's `Post` after the result's stores**, the mirror returning `r` and `tc`. -/
theorem post_ok {r : Model.BusResultRust} {tc : Model.TState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hA : PreA env a regs m) (h2 : regs .x2 = top)
    (hB : BaseM env ret top regs m M)
    (hVO : VecOk env M (M.getMem (top + 18446744073709550680#64)) (M.getMem (top + 18446744073709550704#64))
      (M.getMem (top + 18446744073709550696#64)))
    (hG : a.G = some (r, tc)) (hTr : TrF env a regs M tc) (hRV : ResV env top M r) :
    VerifyBusBalance.Post env a.l a.bc a.t regs m R (OkMem top (regs .x10) M) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := by omega
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (by omega)).1
  have hlo := ok_lo (M := M) hC hlim
  unfold VerifyBusBalance.Post
  rw [show (Model.verifyBusBalanceRust a.l a.bc).run a.t = some (r, tc) from hG]
  exact ⟨res_at (hk_of hlo hB.1.1.2.1) (next_eq hlo) hRV hVO (by rdr) (by rdr) (by rdr) (by rdr) (by rdr)
    (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr),
    tr_ok hC hlim hA h2 hB hTr.1⟩

end Rv64mc.Proof.Bus.BusBalW.Tail
