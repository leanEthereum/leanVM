module

public import ProverX64V3Clmul.Ntt.Deep.DeferZero
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a deferred task's last new line and the lines' length

- `c139_c146`: after `memset`, to the last new line (`need - 1`).
- `c146_c152`: the last new line's 64 bytes written (inside worker `0`'s line, `Ok.runF_line`; the cut drops the
  line's region, whose bytes are outer memory).
- `c152_c157`: the lines' length set to `need`, then the deferred `run_layers`' call (`P157`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt (ScratchF)
open ProverX64V3Clmul.Ntt.HandOver (Acc inRange_add' inRange_one live_not_rtMem ofNat_toNat')

set_option Elab.async false

public section

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

/-- **After `memset`, the last new line** (`c139` to `c146`). -/
theorem c139_c146 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c139 (x.P139 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c146 (x.P146 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hln, hnl, g48, g53, g58, g52⟩ := hA.p
  have hgh := hpd.1
  let env := c139.envAt k g st.data
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.scr.2.2.2.2.2.2.1
  have hnl64 : x.need < 2 ^ 64 := by omega
  have hn1 : 1 ≤ x.need := by omega
  have hsum : (Sym.bin .add .W64 (.var 58) (.bin .sub .W64 (.var 53) (.var 48))).eval env =
      BitVec.ofNat 64 x.need := by
    show g 58 + (g 53 - g 48) = _
    rw [g58, g53, g48, BitVec.add_comm, BitVec.sub_add_cancel]
  refine At2.walk hp hA w139 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hF' := hx.runF_edge hF (hm.sameOutside_within hA.wf (wi_edge w139_0)) hk (hm.df.trans hF.df)
  have hpd' : x.PD t (gOf σ146 env) := hpd.congrσ (σ' := σ146) (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
  have e57 : gOf σ146 env 57 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1)) := by
    show BitVec.ofNat 64 18446744073709551552 + (g 52 + (Sym.bin .shl .W64
      (.bin .add .W64 (.var 58) (.bin .sub .W64 (.var 53) (.var 48))) (.lit 6)).eval env) = _
    rw [shl6_eval hsum, g52, show 64 * x.need = 64 * (x.need - 1) + 64 by omega, BitVec.ofNat_add, m64_add]
  have e55 : gOf σ146 env 55 = BitVec.ofNat 64 (x.need - 1) := by
    show (Sym.bin .add .W64 (.var 58) (.bin .sub .W64 (.var 53) (.var 48))).eval env - BitVec.ofNat 64 1 = _
    rw [hsum, ofNat_sub_ofNat' hn1 hnl64]
  have hnew := hx.c146_new (k := k) (d := st'.data) hpd'.1 hF' hnl hn1 e57
  exact .done _ ⟨gOf σ146 env, hA.next (S := w139.S0) (B := c146) (σ := σ146) (p := 17) (lim := []) hm hpc w139_0
    hnew.1 (aliasesD_ok (c := c146) (by decide) rfl hpd' (hx.runF_E hF')) hnew.2
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w139_0_cov (fun _ h ↦ h)) ⟨hpd', _, σ, l, len, hF', hln, hnl, e55, e57⟩⟩

/-- **The last new line zeroed** (`c146` to `c152`): its bytes are worker `0`'s line's, outer memory; ghost `53`
the lines needed. -/
theorem c146_c152 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c146 (x.P146 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c152 (x.P152 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hln, hnl, g55, g57⟩ := hA.p
  have hgh := hpd.1
  let env := c146.envAt k g st.data
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.scr.2.2.2.2.2.2.1
  have hn1 : 1 ≤ x.need := by omega
  have hfb := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c146) (by decide) hgh (r := 0) (by decide)]; rfl
  have hb17 : env.regions[17]? = some (l.1 + BitVec.ofNat 64 (64 * (x.need - 1)), 64) := by
    show (c146.regions g)[17]? = _
    rw [Cut.regions_get, show c146.rs[17]? = some (57, 64) from rfl, Option.map_some, g57]
  have hlb : (l.1 + BitVec.ofNat 64 (64 * (x.need - 1))).toNat = l.1.toNat + 64 * (x.need - 1) :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hline : ∀ p, InRange l.1 (64 * x.need) p → InRange (lineBlock l).1 (lineBlock l).2 p := fun p hp ↦
    lt_of_lt_of_le hp (by unfold lineBlock lineBytes; dsimp only; omega)
  have h17 : ∀ a, InLim env [(17, 0, 64)] a → InRange l.1 (64 * x.need) a := fun a h ↦ by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb17, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    rw [hlb] at h1 h2
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  have hrsp : rspOf st.data = rspOf x.m0 - BitVec.ofNat 64 152 := (hA.m.regs .rsp _ rfl).trans (by
    show env.base 0 + BitVec.ofInt 64 56 = _
    rw [Env.base_eq hreg0]
    exact fb56 _)
  refine At2.walk hp hA w146 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (wi_edge w146_0)
  have hrunW := hx.runF_line hF hrsp (Sc' := 0) (nb := 64 * x.need) (by omega) hline
    (hW.mono fun a h ↦ .inl (h17 a h)) hk (hm.df.trans hF.df)
  let σ' : List (Nat × Sym) := [(53, .bin .add .W64 (.var 55) (.lit 1))]
  have hpd' : x.PD t (gOf σ' env) := hpd.congrσ (σ' := σ') (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
  have e53 : gOf σ' env 53 = BitVec.ofNat 64 x.need := by
    show g 55 + BitVec.ofNat 64 1 = _
    rw [g55, ← BitVec.ofNat_add, Nat.sub_add_cancel hn1]
  refine .done _ ⟨gOf σ' env, hA.next_out (S := w146.S0) (B := c152) (σ := σ') (p := 17) (lim := [(17, 0, 64)])
    hm hpc w146_0 (fresh2_none (by decide)) (aliasesD_ok (c := c152) (by decide) rfl hpd' (hx.runF_E hrunW))
    (fun q hq ↦ by simp [c152, base] at hq) (fun a h ↦ ?_) ⟨hpd', _, σ, l, len, hrunW, hnl, e53⟩⟩
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · exact (covered_cov (ex := []) (fun _ _ ↦ rfl) w146_0_cov (H := NoH g) (H' := NoH (gOf σ' env))
        (fun _ h ↦ h) a (.inl (by rw [List.append_nil]; exact h))).imp_right .inl
    · exact .inr (.inr fun ho ↦ (hx.own_safe ho).not_rtMem (hx.line_rtMem hF (hline a (h17 a h))).1)
  · exact h.elim

/-- **The lines' length** (`c152` to `c157`): set to `need`, the task's words now within it. -/
theorem c152_c157 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c152 (x.P152 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hnl, g53⟩ := hA.p
  have hgh := hpd.1
  let env := c152.envAt k g st.data
  have hb7 : env.regions[7]? = some (x.cell0, 40) := by
    rw [show env.regions[7]? = _ from regions_rsH (c := c152) (by decide) hgh (r := 7) (by decide)]; rfl
  have hcnw : NoWrap x.cell0 scratchCellBytes := hF.scr.2.2.2.2.2.2.2.2.2
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.scr.2.2.2.2.2.2.1
  have hnl64 : x.need < 2 ^ 64 := by omega
  have h53 : (Sym.var 53).eval env = BitVec.ofNat 64 x.need := g53
  refine At2.walk hp hA w152 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (wi_edge w152_0)
  have hlen' : WordAt st'.data.dmem (x.cell0 + 24#64) 8 x.need := by
    have h := wordAt_of_write (hm.bytesAt_write hb7 (o := 24) (n := 8) (v := .var 53) (by decide) fun i hi ↦
      beq_iff_eq.mp (List.all_eq_true.mp w152_len i (List.mem_range.mpr hi)))
    rw [h53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl64] at h
    exact h
  have hF1 : ScratchF st'.data.dmem x.cell0 l (2 ^ 64 - 1) x.need :=
    hF.scr.setLen hk hW (fun i hi hi' hRw ↦ by
      have hi40 : i < 40 := hi
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hRw
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb7] at hb
      cases hb
      unfold NoWrap scratchCellBytes at hcnw
      dsimp only at h1 h2
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega) hlen' hnl
  have hrun' := hx.runF_own hF (fun a h ↦ .inr (cell_lim hx (c := c152) (by decide) hgh (by decide) h)) hW hk
    (hm.df.trans hF.df) hF1
  let σ' : List (Nat × Sym) := [(56, .bin .shl .W64 (.var 53) (.lit 3))]
  have hpd' : x.PD t (gOf σ' env) := hpd.congrσ (σ' := σ') (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
  exact .done _ ⟨gOf σ' env, hA.next (S := w152.S0) (B := c157) (σ := σ') (p := 17) (lim := [(7, 24, 32)]) hm hpc
    w152_0 (fresh2_none (by decide)) (aliasesD_ok (c := c157) (by decide) rfl hpd' (hx.runF_E hrun'))
    (fun q hq ↦ by simp [c157, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w152_0_cov (fun _ h ↦ h))
    ⟨hpd', _, σ, l, x.need, hrun', by unfold need; omega, shl3_eval h53⟩⟩

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
