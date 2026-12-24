module

public import ProverX64V3Clmul.Ntt.Transform.Tls

/-!
# From `c430` to the gathered passes' dispatch (`c439`) or past them (`c820`)

`Call.s430`: with no gathered pass to run (`max(par_log, log_d - deep) ≤ start`, so `deep_start = start`), the
edge to `c820`, the source's tag `1` (`InPlace`, a `Lanes` tag `3` comes with a pass to run); else the call of
`__tls_get_addr` (`Call.tlsLeaf`) into `c439`. No panic on the way.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Model.Ntt (parLog)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- **From `c430`**: to `c820` with no gathered pass, else `__tls_get_addr`'s call into `c439`. -/
theorem Call.s430 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) (hT : PMTls c PM) {Sr : Nat}
    (htls : TlsGetAddrSpec c.rt Sr (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hSr : Sr ≤ c.S - fsz) :
    c.From k PM c430 (fun s ↦ c.Lands k PM c439 s ∨ c.Lands k PM c820 s) := by
  intro g st hA
  change At2 k c.m0 fsz c.Out (c.heap 430) c430 (fact c PM 430) g st at hA
  have hb := hA.p.1.2
  have h25 := hb.g25 (by decide)
  have h26 := hb.g26 (by decide)
  have h32 := hb.t32 (.inl rfl)
  have h32s := hb.t32s (.inl rfl)
  have e2 : (g 2).toNat = c.a.start := g_start hp hA
  have hds : c.plan.deepStart = max (max (c.a.N - deepFit c.a.N c.a.numNtts c.a.start) (parLog c.T c.a.N)) c.a.start :=
    deepStart_eq c.T c.a.N c.a.numNtts c.a.start
  have hcond : SBool.eval (c430.envAt k g st.data) cond430 = decide ((g 25).toNat ≤ (g 2).toNat) :=
    le_eval _ (.var 25) (.var 2)
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w430_leaves ⟨trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no gathered pass: the source's tag `1`, `deep_start = start`
    obtain ⟨h0, -⟩ := hc
    change SBool.eval _ cond430 = true at h0
    rw [hcond, decide_eq_true_eq] at h0
    have h33 : gOf [(33, .var 32)] (c430.envAt k g st.data) 33 = g 32 := rfl
    have hno : ¬ c.a.start < c.plan.deepStart := by rw [hds]; omega
    refine .done _ (.inr (.inr ⟨_, Call.stepG (A := c430) (B := c820) hPM ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ hA hm hpc w430_0 (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) rfl
      (by decide) (by show c.EdgeOk 430 820; simp [Call.EdgeOk, hno])
      (baseF_carry (by decide) (by decide) (by decide) (by decide) (by decide) hb (gOf_lt30 rfl _)
        (hm.df.trans hb.b0.df) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun _ => ?_) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (by decide))⟩))
    rw [h33]
    rcases h32 with h | h
    · exact absurd (h32s h.1) (by omega)
    · exact .inr ⟨h.1, hno⟩
  · -- a gathered pass: `__tls_get_addr`'s call into `c439`
    obtain ⟨h0, -⟩ := hc
    change SBool.eval _ cond430 = false at h0
    rw [hcond, decide_eq_false_iff_not] at h0
    obtain ⟨hr430, hs430, -⟩ := tls_regs.2.2.2.2
    have hAp : Plain c430 := ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩
    -- the source's words from `8`, kept by the walk, when the tag is `3`
    have hsrc1 : g 32 = 3#64 → c.SrcAt s.data := fun h3 =>
      (hb.src (.inl ⟨.inl rfl, h3⟩)).walk hp hA hAp hm (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide)
        (by
          have := w430_1
          simp only [callOk2, Bool.and_eq_true] at this
          exact this.1.1.1.1.2)
    refine Eventually.mono (Call.tlsLeaf (A := c430) (B := c439) (i := 430) (j := 439) (S := w430.S1) (σ := []) hp hPM hT htls hplt hSr
      ⟨rfl, rfl, rfl, rfl⟩ baseT_like rfl (by decide)
      (fun _ _ _ h => h) hA hm hpc (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) w430_1 rfl hr430 hs430
      ?_) fun s h => h.imp_right .inl
    intro g' d glow g30 gσ hdf hkeep
    refine ⟨by decide, ⟨⟨hdf, by rw [glow 21 (by decide)]; exact hb.b0.logd, by rw [glow 29 (by decide)]; exact hb.b0.num⟩,
      fun _ => by rw [glow 22 (by decide)]; exact hb.g22 (by decide),
      fun _ => by rw [glow 23 (by decide)]; exact hb.g23 (by decide), fun h => absurd h (by decide),
      fun _ => by rw [glow 25 (by decide)]; exact h25, fun _ => by rw [glow 26 (by decide)]; exact h26,
      fun _ => by rw [glow 27 (by decide)]; exact hb.g27 (by decide),
      fun _ => by rw [gσ 32 (by decide)]; exact h32,
      fun _ h => by rw [gσ 32 (by decide)] at h; rw [glow 2 (by decide), glow 25 (by decide)]; exact h32s h,
      fun _ => ⟨by rw [glow 2 (by decide), glow 25 (by decide)]; omega, g30⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), SegAt.none (by decide), fun h i hi => ?_⟩⟩
    -- the source's words from `8` at `c439`: the call kept them
    have h3 : g 32 = 3#64 := by
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · rwa [gσ 32 (by decide)] at h
      · exact absurd h (by decide)
    rw [hkeep _ (ProverAsm.Commit.X64.inRange_add _ (by omega))]
    exact hsrc1 h3 i hi

end

end

end ProverX64V3Clmul.Ntt.Transform
