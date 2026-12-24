module

public import ProverX64V3Clmul.Ntt.Transform.Run
public import ProverX64V3Clmul.Ntt.Transform.ValTpHin
public import ProverX64V3Clmul.Ntt.Transform.ValGaHin

/-!
# `transform` meets its contract, the transpose's and the gathered passes' segments proved

`Call.seg_tp`: the transpose's segment (`c291` to `c427`), from its head (`Call.tp_hin`) and its end
(`Call.tp_hout`). `Call.seg_ga` (`ValGaHin`): a gathered pass's segment (`c602` to `c457`). `with_message`'s
segment is unreachable (`seg_withMessage`). `transform_spec_tp`: `transform_spec` with those three segments
discharged, under the transpose's closure's contract (`TlmSpec`), the gathered pass's (`GatheredRunSpec`), the
pool's for race-free jobs (`DrainSpecRaceFree`) at each job's stack, the futex wake's (`FutexWakeSpec`), their
stacks within `transform`'s below its frame. Worker `0`'s `SCRATCH` cell is apart from the GOT slots by
`TransformPre`'s `TlsScratch` (`TlsScratch.gotApart`). The deep pass's and the hand-over's segments stay
hypotheses.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Ntt.Transpose
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)
open ProverAsm.Contract.Commit.TransformJobs (ScratchCellByte CellSame)

@[expose] public section

section
variable [Host] {k : Nat} {c : Call}

/-- **The transpose's segment**, from its head and its end. -/
theorem Call.seg_tp {St Sw : Nat} (hk : Placed code k) (h : Pre c)
    (hd : DrainSpecRaceFree c.rt (tlmStack St) c.cell c.sc.off) (hs : TlmSpec c.rt St (c.sc.tbs 0) c.sc.off)
    (hw : FutexWakeSpec Sw) (hSd : tlmStack St + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c291 c427 := by
  -- Worker `0`'s `SCRATCH` cell is apart from the GOT slots (`PoolReady`'s `TlsScratch`).
  have hGot : ∀ p, ScratchCellByte (c.sc.tbs 0) c.sc.off p → GotApart p 1 := by
    obtain ⟨-, -, -, ⟨-, -, ⟨w0, -, hw0⟩, hTls, -⟩, -⟩ := h.pre
    exact fun p hp ↦ hTls.gotApart (Nat.lt_of_le_of_lt (Nat.zero_le _) hw0) hp
  exact tp_seg hk (fun g st hA ↦ c.tp_hin h hd hs hw hSd hSw hGot g st hA)
    (fun g st d hA hK ↦ c.tp_hout g st d hA hK)
    (fun _ _ h ↦ by
      unfold Call.heap at h ⊢
      rw [ite_eq_left (by decide)] at h
      rw [ite_eq_right (by decide)]
      unfold InRange at h ⊢
      omega) fun _ h ↦ h

/-- **`transform` meets its contract**, `transform_spec` with the transpose's, the gathered passes' and
`with_message`'s segments proved. -/
theorem transform_spec_tp (hk : Placed code k) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    {Sr St Sw : Nat} (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + fsz ≤ S)
    (hd : DrainSpecRaceFree rt (tlmStack St) cell off) (hs : TlmSpec rt St tb off) (hw : FutexWakeSpec Sw)
    (hSd : tlmStack St + drainFrame + 8 + fsz ≤ S) (hSw : Sw + 8 + fsz ≤ S)
    {Sg : Nat} (hdg : DrainSpecRaceFree rt Sg cell off)
    (hgr : ∀ tbs : Nat → BitVec 64, tbs 0 = tb →
      ProverAsm.Contract.Commit.TransformJobs.GatheredRunSpec rt Sg cell tbs off)
    (hSg : Sg + drainFrame + 8 + fsz ≤ S)
    (hdp : ∀ c, Pre c → c.Of rt S Ss cell tb off → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158)
    (hho : ∀ c, Pre c → c.Of rt S Ss cell tb off → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417)
    (hrep : ProverAsm.Contract.Commit.TransformJobs.ReplicateFnSpec rt (S - fsz) cell tb off) :
    TransformSpec rt S Ss cell tb off := by
  refine transform_spec hk htls hplt hSr hrep (fun c hp hc ↦ ⟨?_, ?_,
    seg_withMessage fun _ _ h ↦ baseF_926 h.1, hdp c hp hc, hho c hp hc⟩) <;>
    obtain ⟨hrt, hS, hcell, htb, hoff, -⟩ := hc
  · exact Call.seg_tp hk hp (by rw [hrt, hcell, hoff]; exact hd) (by rw [hrt, htb, hoff]; exact hs) hw
      (by rw [hS]; exact hSd) (by rw [hS]; exact hSw)
  · exact Call.seg_ga hk hp (by rw [hrt, hcell, hoff]; exact hdg) (by rw [hrt, hcell, hoff]; exact hgr _ htb) hw
      (by rw [hS]; exact hSg) (by rw [hS]; exact hSw)

end

#guard_axioms transform_spec_tp

end

end ProverX64V3Clmul.Ntt.Transform
