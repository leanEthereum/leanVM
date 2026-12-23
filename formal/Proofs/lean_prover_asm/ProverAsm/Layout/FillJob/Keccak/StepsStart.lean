module

public import ProverAsm.Layout.FillJob.Keccak.StepKit
public import ProverAsm.Layout.FillJob.Keccak.Spec

/-!
# `KECCAK`'s block closure: the start's step

From `c0` the guard `32 t < nRows`: past the trace rows the piece's end, the buffer the padding block (`blockOut`);
else `memset` zeroes the block's lanes (`3592(%rsp)`, `32 · 200` bytes) and the walk returns at `cM0` with the words
it computed first (`PostW`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff FrameAt)

@[expose] public section

section
variable [Host] {k : Nat} {J : Job}

/-- The buffer `BufB` at a state whose buffer bytes are the start's. -/
theorem buf_same (hJ : Start J) {d : MachineData}
    (hs : ∀ i < 8 * runRows * 137, d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i)) =
      J.m0.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i))) :
    BufB d.dmem (rspOf J.m0 + BitVec.ofNat 64 bufOff) (ProverAsm.Contract.Layout.padBuf .keccak) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb := (bufB_iff (by
    unfold NoWrap at hnw ⊢
    rw [frame_off_toNat hJ (by decide)]
    simp only [bufOff, frameSize, show ProverAsm.Model.Witness.Tables.TableKind.keccak.nCommittedColumns = 137 from rfl]
      at hnw ⊢
    omega)).mp hpre.2.2.1
  intro c hc kk hkk u hu
  rw [add_off, hs _ (by
    simp only [show ProverAsm.Model.Witness.Tables.TableKind.keccak.nCommittedColumns = 137 from rfl] at hc
    have : kk < 32 := hkk
    simp only [runRows]
    omega), ← add_off]
  exact hb c hc kk hkk u hu

/-- **`c0`'s step**: past the trace rows to the end, else `memset` of the lanes to `cM0`. -/
theorem step_c0 (hp : Placed code k) (hJ : Start J) {Sm : Nat} (hms : MemsetSpec Sm) (hSm : Sm + 8 ≤ J.S)
    {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) : StepOk fact k J 0 := by
  intro g st hA
  rw [show node 0 = c0 from rfl, hf J 0 (by decide)] at hA
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨rfl, hst⟩ : g = startG J.y J.m0 ∧ st.data = J.m0 := by simpa [preFact] using hA.p
  obtain ⟨h32, hrbx, hr15, hr12, -, hr14, -, hrcx, -⟩ := hpre.1
  have hC : Common J (startG J.y J.m0) st.data :=
    ⟨⟨J.σ0, by rw [hst]; exact BlockRtAt.of_pre hpre⟩, by rw [hst]; exact hpre.2.2.2.2.2.1, fun _ _ => rfl⟩
  have h17 : startG J.y J.m0 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have e101 : (startG J.y J.m0 101).toNat = J.nR := hrcx
  have e115 : (startG J.y J.m0 115).toNat = J.st := by
    rw [show startG J.y J.m0 115 = reg J.m0 .r15 from rfl, hr15]
    exact Nat.mul_comm _ _
  have hbase : ∀ {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}, B.rs[0]? = some (17, frameSize + 8) →
      g' 17 = startG J.y J.m0 17 → (B.envAt k g' d).base 0 = Fragment.fragBase J.m0 := fun {B g' d} hB h => by
    rw [Env.base_eq (b := g' 17) (n := frameSize + 8) (by show (B.regions _)[0]? = _; rw [Cut.regions_get, hB]; rfl),
      h, h17]
  have hev : ∀ {x : Nat}, ((c0.envAt k (startG J.y J.m0) st.data).vars x) = startG J.y J.m0 x := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w0 ⟨trivial, by rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- past the trace rows: the end, the buffer the padding block
    obtain ⟨hkp, hmem⟩ := leaf_c0_0
    have ek := fun x (hx : x ∈ keepL ++ [103, 105, 112, 113, 114]) =>
      gOf_svKeep hkp (env := c0.envAt k (startG J.y J.m0) st.data) hx
    have hge : J.nR ≤ J.st := by
      have h := hc.1
      dsimp only at h
      rw [c0Cond_eval (E := c0.envAt k (startG J.y J.m0) st.data) e101 e115] at h
      exact of_decide_eq_true h
    have hsame : ∀ p, st'.data.dmem.get? p = J.m0.dmem.get? p := fun p => by
      rw [hm.sameOutside_within hA.wf (writesWithin_nil hmem []) p fun ⟨_, hq, _⟩ => List.not_mem_nil hq]
      show st.data.dmem.get? p = _
      rw [hst]
    have hblk : blockOut .keccak J.a J.t = ProverAsm.Contract.Layout.padBuf .keccak := by
      have h' : ¬ J.t * runRows < fillRows .keccak J.a.trace := by simp only [Job.st, Job.nR] at hge; omega
      simp only [blockOut, h', ↓reduceIte]
    refine .done _ (.inl (e_done hpre hJ.s8 (hA.next (B := cE) (σ := kσ c0 cE w0.S0) (p := pOf edgeCap c0 cE)
      (lim := dirtyAll) hm hpc edge_c0_cE_0 (fresh2_none (by decide +kernel))
      (fun q hq => (List.not_mem_nil hq).elim) (align_ok h32 h8 hnw (hbase rfl (ek 17 (by decide))))
      (fun a h => .inl (inLim_keep rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) (h.resolve_right id)))
      ⟨common_leaf hJ hA rfl hC hm (writesWithin_nil hmem _) fun x hx => ek x (List.mem_append_left _
        (List.mem_cons_of_mem 17 hx)), fun x hx => ek x (List.mem_append_right _ hx), ?_⟩)))
    rw [hblk]
    exact buf_same hJ fun i _ => hsame _
  · -- the lanes' `memset`, to `cM0`
    obtain ⟨hkp, hsv, hrdi, hrsi, hrdx, hrsp, hwb⟩ := leaf_c0_1
    have hlt : J.st < J.nR := by
      have h := hc.1
      dsimp only at h
      rw [c0Cond_eval (E := c0.envAt k (startG J.y J.m0) st.data) e101 e115] at h
      exact Nat.lt_of_not_le (of_decide_eq_false h)
    have e114 : (startG J.y J.m0 114).toNat = min runRows (J.a.height - J.st) := by
      rw [show startG J.y J.m0 114 = reg J.m0 .r14 from rfl, hr14, Nat.mul_comm]
    set E := c0.envAt k (startG J.y J.m0) st.data with hE
    have ek : ∀ (d : MachineData), ∀ x ∈ keepL, gC (cσ [] c0 cM0 w0.S1) [] [] E d x = startG J.y J.m0 x :=
      fun d x hx => gOf_svKeep hkp (env := E) hx
    have ev : ∀ (d : MachineData) x e, (x, e) ∈ [(1006, nS), (1007, .var 112), (1040, .var 103), (1043, .var 114),
        (1117, .var 101)] → gC (cσ [] c0 cM0 w0.S1) [] [] E d x = e.eval E :=
      fun d x e h => gOf_of_sv (sv_of_svIs hsv h)
    have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
    have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hr0]
      exact BitVec.add_zero _
    have hC1 : Common J (startG J.y J.m0) st1.data :=
      common_leaf hJ hA rfl hC hm (writesWithin_widen hwb le_rfl (by decide)) fun _ _ => rfl
    have hbuf : ∀ i < 8 * runRows * 137, bufOff + i < frameSize := fun i hi => by
      simp only [bufOff, frameSize, runRows] at hi ⊢
      omega
    have hs1 : ∀ i < 8 * runRows * 137, st1.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i)) =
        J.m0.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i)) := fun i hi => by
      refine (hm.sameOutside_within hA.wf hwb _ fun h => ?_).trans (by show st.data.dmem.get? _ = _; rw [hst])
      obtain ⟨q, hq, b, sz, hb, -, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h2
      rw [frame_off_toNat hJ (hbuf i hi), Fragment.fragBase_toNat h8] at h2
      simp only [bufOff] at h2
      omega
    have hd3592 := frame_off_toNat hJ (o := 3592) (by decide)
    have hin : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 3592) 6400 q →
        (rspOf J.m0).toNat + 3592 ≤ q.toNat ∧ q.toNat < (rspOf J.m0).toNat + 3592 + 6400 := fun q h => by
      unfold NoWrap at hnw
      rwa [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hd3592]; simp only [frameSize] at hnw; omega), hd3592] at h
    have hpc' : Stop.Ok E k st1 (.callAt (.load 5 0 8) cM0.i) := hpc
    refine (memset_call hms hSm hJ hA rfl rfl rfl rfl (fun a h => ?_) hC.2.1 hm hpc' (o := 3592) (n := 6400)
      (P' := fact J 1) (A := c0) (B := cM0) (σ := cσ [] c0 cM0 w0.S1) (res := []) (p := pOf edgeCap c0 cM0)
      hrdi hrsi hrdx hrsp (by decide) (by decide) call_c0_cM0 (by decide)
      (fun d a h => inLim_keep (A := c0) (B := cM0) rfl rfl rfl rfl (ek d 17 (by decide)) (ek d 21 (by decide))
        (inLim_dirty0 (l := c0.dirty) (by decide) h fun q hq => absurd hq List.not_mem_nil))
      (fun d q hq => absurd hq List.not_mem_nil)
      (fun d => align_ok h32 h8 hnw (hbase rfl (ek d 17 (by decide)))) fun st2 hk hdf2 hbytes hso2 => ?_).mono
      fun st2 h => .inr ⟨1, _, h, by
        simp only [μ, preCuts_length, show (1 : Nat) < 100 by decide, show (0 : Nat) < 100 by decide, ↓reduceIte]
        omega⟩
    · obtain ⟨q, hq, -⟩ := h
      exact absurd hq List.not_mem_nil
    rw [hf J 1 (by decide)]
    have hns : ∀ i < 8 * runRows * 137, ¬ (InRange (rspOf J.m0 + BitVec.ofNat 64 3592) 6400
        (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i)) ∨ scratch st1.data Sm (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i))) :=
      fun i hi h => h.elim (fun h => by
        have := hin _ h
        rw [frame_off_toNat hJ (hbuf i hi)] at this
        simp only [bufOff] at this
        omega) (frame_not_scratch hJ hSm hrsp1 (hbuf i hi))
    refine ⟨⟨common_call hJ hSm hrsp1 hC1 hk (W := fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 3592) 6400 q)
        (fun q h => ?_) hso2 (hdf2.trans hC1.2.1.symm) fun x hx => ek _ x (List.mem_cons_of_mem 17 hx), hlt,
      ⟨?_, ?_, ?_, ?_, ?_⟩, buf_same hJ fun i hi => (hso2 _ (hns i hi)).trans (hs1 i hi)⟩, fun j hj => ?_⟩
    · have hfnw := hJ.frame_noWrap
      obtain ⟨h1, h2⟩ := hin q h
      unfold NoWrap at hfnw hnw
      unfold InFrameB
      rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw, Fragment.fragBase_toNat h8]
      simp only [frameSize] at hnw ⊢
      omega
    · rw [ev _ 1006 nS (by decide), nS_eval e101 e115 e114 hlt]
      rfl
    · rw [ev _ 1007 (.var 112) (by decide)]
      exact eq_ofNat_of_toNat hr12
    · rw [ev _ 1040 (.var 103) (by decide)]
      exact eq_ofNat_of_toNat hrbx
    · rw [ev _ 1043 (.var 114) (by decide)]
      exact eq_ofNat_of_toNat e114
    · rw [ev _ 1117 (.var 101) (by decide)]
      exact eq_ofNat_of_toNat hrcx
    · show BytesAt _ _ _
      simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [show ProverAsm.Statement.Transcript.lanesBytes zeroSt = List.replicate 200 0 by decide]
      intro i hi
      simp only [List.length_replicate] at hi
      have hb := hbytes (200 * j + i) (by have : j < 32 := hj; simp only [List.length_replicate]; omega)
      rw [add_off] at hb ⊢
      rw [show 3592 + 200 * j + i = 3592 + (200 * j + i) by omega]
      simpa only [List.getElem_replicate] using hb

end

end

end ProverAsm.Layout.FillJob.Keccak
