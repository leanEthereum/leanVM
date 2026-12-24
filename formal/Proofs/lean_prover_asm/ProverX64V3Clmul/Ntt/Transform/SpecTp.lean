module

public import ProverX64V3Clmul.Ntt.Transform.Run
public import ProverX64V3Clmul.Ntt.Transform.ValTpHin
public import ProverX64V3Clmul.Ntt.Transform.ValTls
public import ProverX64V3Clmul.Ntt.Transform.ValReplPM

/-!
# `transform` meets its contract, the transpose's segment proved

`Call.seg_tp`: the transpose's segment (`c291` to `c427`), from its head (`Call.tp_hin`) and its end
(`Call.tp_hout`). `with_message`'s segment is unreachable (`seg_withMessage`). `transform_spec_tp`:
`transform_spec` with those two segments and the phase-memory part's needs at the calls of `__tls_get_addr`
(`pm_tls`) discharged, under the transpose's closure's contract (`TlmSpec`), the
pool's for race-free jobs (`DrainSpecRaceFree`), the futex wake's (`FutexWakeSpec`), their stacks within
`transform`'s below its frame, and worker `0`'s `SCRATCH` cell apart from the GOT slots (`hGot`, a fact of
`TlsScratch` still to come). The gathered passes', the deep pass's and the hand-over's segments stay hypotheses.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Ntt.Transpose
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

section
variable [Host] {k : Nat} {c : Call}

/-- **The transpose's segment**, from its head and its end. -/
theorem Call.seg_tp {St Sw : Nat} (hk : Placed code k) (h : Pre c)
    (hd : DrainSpecRaceFree c.rt (tlmStack St) c.cell c.sc.off) (hs : TlmSpec c.rt St (c.sc.tbs 0) c.sc.off)
    (hw : FutexWakeSpec Sw) (hSd : tlmStack St + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (hGot : ∀ p, tlmCell (c.sc.tbs 0) c.sc.off p → GotApart p 1) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c291 c427 :=
  tp_seg hk (fun g st hA ↦ c.tp_hin h hd hs hw hSd hSw hGot g st hA) (fun g st d hA hK ↦ c.tp_hout g st d hA hK)
    (fun _ _ h ↦ by
      unfold Call.heap at h ⊢
      rw [ite_eq_left (by decide)] at h
      rw [ite_eq_right (by decide)]
      unfold InRange at h ⊢
      omega) fun _ h ↦ h

/-- **`transform` meets its contract**, `transform_spec` with the transpose's and `with_message`'s segments
proved. -/
theorem transform_spec_tp (hk : Placed code k) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    {Sr St Sw : Nat} (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + fsz ≤ S)
    (hd : DrainSpecRaceFree rt (tlmStack St) cell off) (hs : TlmSpec rt St tb off) (hw : FutexWakeSpec Sw)
    (hSd : tlmStack St + drainFrame + 8 + fsz ≤ S) (hSw : Sw + 8 + fsz ≤ S)
    (hGot : ∀ p, tlmCell tb off p → GotApart p 1)
    (hga : ∀ c, Pre c → c.Of rt S Ss cell tb off → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c602 c457)
    (hdp : ∀ c, Pre c → c.Of rt S Ss cell tb off → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158)
    (hho : ∀ c, Pre c → c.Of rt S Ss cell tb off → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417)
    (hrep : ProverAsm.Contract.Commit.TransformJobs.ReplicateFnSpec rt (S - fsz) cell)
    (hst : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.Steps k c.pm) :
    TransformSpec rt S Ss cell tb off := by
  refine transform_spec hk htls hplt hSr hrep (fun _ _ _ ↦ pm_tls) (fun _ _ _ ↦ ⟨fun _ _ hP hno hr hdi hsi hcx hdx hdf ↦
    Call.pm_repl_at hP hno hr hdi hsi hcx hdx hdf⟩) (fun c hp hc ↦ ⟨?_, hga c hp hc,
    seg_withMessage fun _ _ h ↦ baseF_926 h.1, hdp c hp hc, hho c hp hc⟩) hst
  obtain ⟨hrt, hS, hcell, htb, hoff, -⟩ := hc
  refine Call.seg_tp hk hp (by rw [hrt, hcell, hoff]; exact hd) (by rw [hrt, htb, hoff]; exact hs) hw
    (by rw [hS]; exact hSd) (by rw [hS]; exact hSw) (by rw [htb, hoff]; exact hGot)

end

#guard_axioms transform_spec_tp

end

end ProverX64V3Clmul.Ntt.Transform
