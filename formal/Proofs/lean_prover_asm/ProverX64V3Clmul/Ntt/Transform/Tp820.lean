module

public import ProverX64V3Clmul.Ntt.Transform.Tp842

/-!
# From `c820` to `replicate`'s return (`c841`) or `c842`

`Call.s820`: the source's tag (ghost `33`) is `0` once a gathered pass ran, then the edge to `c842`; else it is `1`
(`InPlace`, no gathered pass ran), and the call of `replicate` (`ReplicateFnSpec`, directive 840) on the window
brings the machine to `c841`. The tag `2` (`Message`) does not occur at `c820` (`BaseAt.t820`), so `replicate`'s
call with the message does not run. What the call needs of the phase-memory part is `PMRepl`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform

set_option Elab.async false

@[expose] public section

/-- **What `replicate`'s call at 840 needs of the phase-memory part `PM`**, with no gathered pass run (the source
`InPlace`), at the callee's entry `d` (RSP the frame's base, RDI the window's words, RSI their count, RCX that
count `>> start`, RDX `0`): `replicate`'s precondition for some runtime and the workers' lines of the dispatches so
far, `held` rows replicated from `msgRows`; and after any return in `ReplicateFnPost`, the ghosts below `20` kept,
the mapped memory kept, a changed byte in the outer memory or not data memory at the entry, and `PM` at `c841`. -/
structure PMRepl [Kraken.Labels] (c : Call) (PM : PMem) : Prop where
  repl : ∀ g d, PM 820 g d → ¬ c.a.start < c.plan.deepStart → rspOf d = g 17 → reg d .rdi = c.a.w →
    (reg d .rsi).toNat = c.a.windowRows * c.a.numNtts →
    (reg d .rcx).toNat = c.a.windowRows * c.a.numNtts / 2 ^ c.a.start → reg d .rdx = 0 → d.df = false →
    ∃ σ lines held msgRows, ReplicateFnPre c.rt (c.S - fsz) σ c.T c.pool c.wp c.cell ⟨c.sc.tbs, c.sc.off, lines⟩
        c.a.numNtts held msgRows [] d ∧
      ∀ g' d', (∀ n < 20, g' n = g n) →
        ReplicateFnPost c.rt (c.S - fsz) σ c.T c.pool c.wp c.cell ⟨c.sc.tbs, c.sc.off, lines⟩ c.a.numNtts
          c.a.firstRow held msgRows [] d d' →
        Kept d.dmem d'.dmem ∧ (∀ a, d'.dmem.get? a ≠ d.dmem.get? a → c.Out a ∨ Unm c.m0 a) ∧ PM 841 g' d'

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- **From `c820`**: to `c842` once a gathered pass ran, else `replicate`'s call on the window into `c841`. -/
theorem Call.s820 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) (hR : PMRepl c PM)
    (hrep : ReplicateFnSpec c.rt (c.S - fsz) c.cell (c.sc.tbs 0) c.sc.off) :
    c.From k PM c820 (fun s ↦ c.Lands k PM c841 s ∨ c.Lands k PM c842 s) := by
  intro g st hA
  change At2 k c.m0 fsz c.Out (c.heap 820) c820 (fact c PM 820) g st at hA
  have hb := hA.p.1.2
  have hB := hb.b0
  have h33 := hb.t820 rfl
  have hAl : BaseLike c820 := ⟨rfl, rfl, rfl, rfl⟩
  have hAp : Plain c820 := hAl.plain
  obtain ⟨r0di, r0si, r0cx, r0dx, r0sp, r1⟩ := w820_regs
  -- the tag `2` does not occur
  have no2 : g 33 ≠ BitVec.ofNat 64 2 := fun h => by
    rcases h33 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> exact absurd h (by decide)
  have c2 : SBool.eval (c820.envAt k g st.data) (.not (.cmp .eq .W64 (.var 33) (.lit 2))) = false → False :=
    fun h0 => by
    change (!CmpOp.apply .eq .W64 (g 33) (BitVec.ofNat 64 2)) = false at h0
    rw [cmp_eq] at h0
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h0
    exact no2 h0
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w820_leaves ⟨rfl, trivial, rfl, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨_, hc, _⟩ => (c2 hc.2.1).elim,
      fun s ⟨_, hc, _⟩ => (c2 hc.2.1).elim, trivial⟩
  · -- the tag `1`: no gathered pass ran, `replicate` on the window
    obtain ⟨h0, -⟩ := hc
    change CmpOp.apply .eq .W64 (g 33) (BitVec.ofNat 64 1) = true at h0
    rw [cmp_eq, decide_eq_true_eq] at h0
    have hno : ¬ c.a.start < c.plan.deepStart := by
      rcases h33 with ⟨h', -⟩ | ⟨-, h'⟩
      · rw [h'] at h0
        exact absurd h0 (by decide)
      · exact h'
    let E := c820.envAt k g st.data
    have hk1 : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept c.m0.dmem s.data.dmem := fun p hp => hk1 p (hA.kept p hp)
    have hw : writesWithin w820.S0 limF = true := by
      have := w820_0
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2
    have hlim : LimOk limF := fun q hq => .inl (List.mem_singleton.mp hq)
    have hPM1 : PM 820 g s.data := hPM.frame 820 820 g g st.data s.data (.inl rfl) (fun _ _ => rfl)
      ((hm.sameOutside_within hA.wf hw).mono fun a h => walkW_of_lim hA hAp hlim h) hk1 hA.p.2
    have hb0 : E.base 0 = g 17 := Env.base_eq (n := fsz + 8) (by
      show (c820.regions g)[0]? = _
      rw [Cut.regions_get]
      rfl)
    have hrsp1 : rspOf s.data = g 17 := by
      rw [show rspOf s.data = _ from hm.regs .rsp _ r0sp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨-, -, -, -, hwin, -, -, hsN, hN63, -⟩ := hp.args
    have hLlt : c.a.windowRows * c.a.numNtts < 2 ^ 64 := hwin.2.1.1
    have l0 : E.load 1 0 8 = BitVec.ofNat 64 c.a.w.toNat :=
      Call.win_load hp hA hAp rfl (o := 0) (by decide)
        (by rw [show ProverAsm.Statement.Commit.off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)
    have l8 : E.load 1 8 8 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts) :=
      Call.win_load hp hA hAp rfl (o := 8) (by decide) hwin.2.1
    have hrdi : reg s.data .rdi = c.a.w := by
      rw [show reg s.data .rdi = _ from hm.regs .rdi _ r0di]
      show E.load 1 0 8 = _
      rw [l0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hrsi : (reg s.data .rsi).toNat = c.a.windowRows * c.a.numNtts := by
      rw [show reg s.data .rsi = _ from hm.regs .rsi _ r0si]
      show (E.load 1 8 8).toNat = _
      rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLlt]
    have hrcx : (reg s.data .rcx).toNat = c.a.windowRows * c.a.numNtts / 2 ^ c.a.start := by
      rw [show reg s.data .rcx = _ from hm.regs .rcx _ r0cx]
      show (BinOp.apply .shr .W64 (E.load 1 8 8) (E.vars 2)).toNat = _
      rw [l8, show E.vars 2 = BitVec.ofNat 64 c.a.start from ofNat_of_toNat (g_start hp hA),
        ProverAsm.Commit.X64.Absorb.shr_apply_toNat _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLlt,
        Nat.shiftRight_eq_div_pow]
    have hrdx : reg s.data .rdx = 0 := hm.regs .rdx _ r0dx
    have hdf : s.data.df = false := hm.df.trans hB.df
    obtain ⟨σ, lines, held, msgRows, hpre, hpost⟩ :=
      hR.repl g s.data hPM1 hno hrsp1 hrdi hrsi hrcx hrdx hdf
    let σc : List (Nat × Sym) := [(35, regV w820.S0 .rbx), (36, .var 33)]
    have glow : ∀ (d : MachineData) n, n < 35 → gC σc [] [] E d n = g n := fun d n hn => by
      have hl : σc.lookup n = none := by
        simp only [σc, List.lookup, show (n == 35) = false from by simp; omega,
          show (n == 36) = false from by simp; omega]
      simp only [gC, List.find?, sv, hl, Option.getD_none]
      rfl
    refine Eventually.mono (At2.callS (Stp := AtStop) (B := c841) hA hm hpc
      (fun m hm' => hrep σ c.T c.pool c.wp ⟨c.sc.tbs, c.sc.off, lines⟩ c.a.numNtts c.a.firstRow held msgRows [] rfl rfl m
        hm') hpre rfl (Rc := fun a => c.Out a ∨ Unm c.m0 a) w820_0 ?_)
      fun s2 h => h.elim (fun h => .inr (.inl ⟨_, h⟩)) .inl
    intro st2 hQ
    obtain ⟨hkept, hchg, hPM2⟩ := hpost _ st2.data (fun n hn => glow st2.data n (by omega)) hQ
    obtain ⟨-, -, ⟨-, hsv, hdf2, -⟩, -⟩ := hQ
    refine ⟨⟨fun a ha => Classical.byContradiction fun hne => ha (.inr (.inl (hchg a hne))), fun a h => h,
        fun r b n hr i hi h => ?_, hkept, hsv.1⟩,
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
      leaf_alias hAl baseT_like hA (glow _ 17 (by decide)) (glow _ 19 (by decide)),
      fun q (hq : q ∈ c841.bounds) => absurd hq List.not_mem_nil,
      fun a h => (leaf_dirty (d := st2.data) hAl baseT_like hA hlim (by decide) (fun a h => h)
        (glow st2.data 17 (by decide)) a h).imp_right .inl, ?_⟩
    · -- the cut's regions are none of the outer memory and data memory at the entry
      have hno' := hA.outer r b n hr (by simp [c820, baseT]) i hi
      rcases h with h | h
      · exact hno' h
      · obtain ⟨-, -, hm0⟩ := hp.regs_safe (Classical.not_not.mp hno')
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hm0
        cases hm0
    · -- the fact at `c841`
      exact ⟨baseF_carry (by decide) (by decide) (by decide) (by decide) (by decide) hb (fun n hn => glow _ n (by omega)) hdf2
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (by decide), hPM2⟩
  · -- the tag `0`: a gathered pass ran, the edge to `c842`
    obtain ⟨-, h1, -⟩ := hc
    change CmpOp.apply .eq .W64 (g 33) (BitVec.ofNat 64 1) = false at h1
    rw [cmp_eq, decide_eq_false_iff_not] at h1
    obtain ⟨h0, hlt⟩ : g 33 = 0#64 ∧ c.a.start < c.plan.deepStart := by
      rcases h33 with h | ⟨h', -⟩
      · exact h
      · exact absurd h' h1
    have e34 : gOf (σ842 w820.S1) (c820.envAt k g st.data) 34 = 0#64 := by
      show (sv (σ842 w820.S1) 34).eval (c820.envAt k g st.data) = _
      simp only [sv, σ842, List.cons_append, List.lookup, beq_self_eq_true, Option.getD_some]
      rw [r1]
      exact h0
    exact .done _ (.inr (.inr ⟨_, Call.stepG (A := c820) (B := c842) hPM hAl ⟨rfl, rfl, rfl, rfl⟩ hA hm hpc
      w820_1 (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) rfl (by decide)
      (by show c.EdgeOk 820 842; simp [Call.EdgeOk, hlt])
      (baseF_carry (by decide) (by decide) (by decide) (by decide) (by decide) hb (gOf_lt30 rfl _)
        (hm.df.trans hB.df) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => e34)
        (fun h => absurd h (by decide)) (by decide))⟩))

/-- **From `replicate`'s return (`c841`)**: to `c842`, the new tag `0`, XMM0 as the call left it (the ghosts
`37`, `38` and `87` to `92`, from `c841v`'s lanes, the machine's). -/
theorem Call.s841 (hk : Placed code k) (hPM : PMOk c PM) : c.From k PM c841 (c.Lands k PM c842) := by
  intro g st hA
  change At2 k c.m0 fsz c.Out (c.heap 841) c841 (fact c PM 841) g st at hA
  have hb := hA.p.1.2
  have hv : ∀ r ls, c841v.S.vreg r = some ls → VecOk (c841v.envAt k g st.data) ls (st.data.zmms.get512 r) := by
    intro r ls h
    change vlookup r [(.mm0, mm0V)] = some ls at h
    unfold vlookup at h
    split at h
    · rename_i hr
      cases h
      subst hr
      intro j hj
      have h512 : AvxWidth.W512.bits = 512 := rfl
      rw [h512] at hj
      have hj8 : j < 8 := by omega
      interval_cases j <;> rfl
    · simp [vlookup] at h
  have hAv : At2 k c.m0 fsz c.Out (c.heap 841) c841v (fact c PM 841) g st := { hA with m := { hA.m with vregs := hv } }
  refine At2.walk (cuts := cuts) (jt := jt) hk hAv w841 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ (.inr ⟨_, Call.stepG (A := c841v) (B := c842) hPM ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ hAv hm hpc w841_0 (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) rfl
      (by decide) (by show c.EdgeOk 841 842; simp [Call.EdgeOk])
      (baseF_carry (by decide) (by decide) (by decide) (by decide) (by decide) hb (gOf_lt30 rfl _)
        (hm.df.trans hb.b0.df) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => ?_)
        (fun h => absurd h (by decide)) (by decide))⟩), trivial⟩
  show (sv (σ841 w841.S0) 34).eval (c841v.envAt k g st.data) = _
  simp only [sv, σ841, List.lookup, beq_self_eq_true, Option.getD_some]
  rw [w841_r14]
  rfl

end

end

end ProverX64V3Clmul.Ntt.Transform
