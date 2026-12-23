module

public import ProverX64V3Clmul.Mle.EvalPar.Entry
public import ProverX64V3Clmul.Mle.PackedEq.Call
import ProverAsm.Heavy

/-!
# `mle_eval_par`'s call of `packed_eq` (x86-64)

At the call (`AtPacked`), `packed_eq` runs on the point's first `low_vars = min(n, 10)` coordinates
into the `Vec` at `F + 152` of the frame (`fb m + 160`), with the `S - 304` bytes of stack below the
frame (`PackedEq.CallAt`, `PackedEq.pre_of_call`); the dispatch's shared memory is the entry's
(`DispParts.dispAt`). `packed_call`: it returns to directive `46` with `PackedEqPost`, or stops.

`mle_eval_par` needs `1744 + Sc` bytes of stack (`stackNeed`): its frame's `304`, and below it the
deepest callee's, `fill_eq_table` on at most `53` coordinates (`FillTab.stackFor 53 Sc`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.MleEvalPar
  ProverX64V3Clmul.Field.MultilinearMleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec PackedEqPost CallAt)

@[expose] public section

/-- `mle_eval_par`'s stack: its frame and, below it, the deepest callee's. -/
def stackNeed (Sc : Nat) : Nat := 1744 + Sc

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m : MachineData} {w0 : Nat}

theorem AtPacked.callAt {st : MachineState} (h : AtPacked k m st) (hS : 304 ≤ S) :
    CallAt m st.data S (S - 304) 304 :=
  ⟨by omega, by decide, h.rsp, h.kept, h.same⟩

/-- **`mle_eval_par`'s call of `packed_eq`**: from the call (`AtPacked`), under `packed_eq`'s contract
for the dispatch `mleDisp` of the worker `w0` at `cell`, the machine returns to directive `46` with
`packed_eq`'s postcondition on the point's first `low_vars` coordinates, or stops. -/
theorem packed_call (hPE : PackedEqSpec rt Sc (mleDisp T pool wp cell w0 sc)) (hS : stackNeed Sc ≤ S)
    (hSc : 160 ≤ Sc) (hpre : MleEvalParPre rt S σ T pool wp cell (addrOf FillTab.inTaskTlsIndex) (addrOf FillTab.inTaskDtpoff)
      sc table point m)
    (hw0 : WordAt m.dmem cell 8 w0) (hlt : w0 < T) {st : MachineState} (h : AtPacked k m st)
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 46) → rspOf st'.data = rspOf st.data + 8#64 →
      PackedEqPost rt (S - 304) σ (mleDisp T pool wp cell w0 sc) sc.lines
        ((mleDisp T pool wp cell w0 sc).W sc.lines st.data.dmem)
        (point.take (min point.length 10)) st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hp := hpre.parts
  have hpre0 := hpre
  obtain ⟨hdf0, hal, hrt, -, -, -, hpt, hpl, hle, -, htab, -, -, hrg, -, -, -, -, -, -, -⟩ := hpre
  unfold stackNeed at hS
  have hst := hrt.1
  have hc := h.callAt (S := S) (by omega)
  have hsh : ∀ q, scratchRet m S q → ¬ (mleDisp T pool wp cell w0 sc).Shared sc.lines m.dmem q :=
    fun q hq ↦ hp.stack q hq
  have hd := hp.dispAt hw0 hlt
  set lv := min point.length 10 with hlv
  have hn : (reg m .r8).toNat = point.length := hpl
  -- The point: off the stack, its bytes the entry's at the call.
  have hptR := hrg.1 (reg m .rcx, 24 * point.length) (by simp [mleRegions])
  have hpt' : BytesAt st.data.dmem (reg m .rcx) (point.flatMap E.toBytes) := fun i hi ↦ by
    rw [hc.agree hst (Fragment.not_scratchRet_of_offStack hst hptR.1 (inRange_of_lt
      (by rwa [length_flatMap_E] at hi)))]
    exact hpt i hi
  have hesAt := MleEval.EsAt.take (MleEval.esAt_of_flatMap hptR.1.1 hpt') lv
  have hlvle : lv ≤ point.length := Nat.min_le_left _ _
  have hlen : (point.take lv).length = lv := by rw [List.length_take]; exact Nat.min_eq_left hlvle
  have hmap : Mapped m.dmem (reg m .rcx) (24 * (point.take lv).length) := fun i hi ↦ by
    have hi' : i < (point.flatMap E.toBytes).length := by rw [length_flatMap_E]; rw [hlen] at hi; omega
    rw [hpt i hi']
    rfl
  have hrA : FillTab.Area S σ (mleDisp T pool wp cell w0 sc) sc.lines m (reg m .rcx)
      (24 * (point.take lv).length) :=
    PackedEq.area_of_arg hp (by simp [tlsIndexRegions])
      (by simp only [List.mem_append]; exact .inr FillTab.vtMem_mleEval)
      (by simp only [List.mem_append]; exact .inl FillTab.constMem_tables)
      (r := (reg m .rcx, 24 * point.length)) (by simp [mleRegions])
      (by have := h.n3; rw [hn] at this; show 0 < 24 * point.length; omega)
      (by show 24 * (point.take lv).length ≤ 24 * point.length; omega) hmap
  obtain ⟨hone, honeA, hs32, hs32Al, hs32A, hs16, hs16Al, hs16A⟩ :=
    PackedEq.consts_of_parts (w0 := w0) hp htab (by simp) (by simp [tlsIndexRegions])
  have hR8 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hS0 : S ≤ (rspOf m).toNat := hst.1
  have hrspN : (rspOf st.data).toNat = (rspOf m).toNat - 304 := hc.rsp_toNat hst
  have hpre' := PackedEq.pre_of_call (r := point.take lv) (o := 160) (Sc := Sc) hc hrt hd hsh
    (h.df.trans hdf0) (by rw [hrspN]; omega)
    (by
      rw [hlen]
      unfold EqTab.frameSize FillTab.stackFor FillTab.levelBytes
      have : lv / 10 ≤ 1 := by omega
      have : 240 * (lv / 10 + 1) ≤ 480 := by omega
      omega)
    hSc (by rw [hlen]; omega) (by rw [h.rdx, hlen, hn]) (by rw [h.rsi]; exact hesAt) (by rw [h.rsi]; exact hrA)
    (by rw [h.rdi]; rfl) (by decide) (by decide) hone honeA hs32 hs32Al hs32A hs16 hs16Al hs16A
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Kraken.label! Field.MultilinearPackedEq.entryLabel := h.pc
  subst hpc
  exact Eventually.bind (hPE (S - 304) σ sc.lines _ (point.take lv) d hpre') fun st' h' ↦
    h'.elim (fun ⟨h1, h2, h3⟩ ↦ cont st' (h1.trans h.ret) h2 h3) fun hs ↦ .done _ (hR _ hs)

end

end ProverX64V3Clmul.Mle.EvalPar
