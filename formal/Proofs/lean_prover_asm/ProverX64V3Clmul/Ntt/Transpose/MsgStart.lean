module

public import ProverX64V3Clmul.Ntt.Transpose.PadStart
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a message lane's first row

`msg_start`: from the lane loop's head to `c240`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

variable [Host] {k : Nat} {x : Ctx}

/-- **A message lane's first row**: to `c240`. -/
theorem msg_start (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) (hPL : PL x g st.data)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {st' : MachineState}
    (hm : Match (c192.envAt k g st.data) w192.S4 st'.data) (hpc : st'.pc = Host.addrOf (k + 240))
    (hp' : x.c.pad ≤ (g 47).toNat)
    (hE : (Sym.bin .add .W64 (.bin .mul .W64 (.var 36) (.var 30))
      (.bin .mul .W64 (.bin .add .W64 (.var 37) (.un .not .W64 (.var 47))) (.load 12 0 8))).eval
        (c192.envAt k g st.data) = BitVec.ofNat 64 (msgIdx x (g 30).toNat (g 47).toNat 0))
    (hmi : msgIdx x (g 30).toNat (g 47).toNat 0 + x.c.tileRows ≤ x.c.msgLen) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 := by
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, hfill⟩ := hPL
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, -, -⟩ := hTS0
  let env := c192.envAt k g st.data
  let g' := gOf σ240 env
  have hok := w192_5
  have hwi : writesWithin w192.S4 [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwi
  have hnone : ∀ a, InLim env [] a → False := fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil
  obtain ⟨_, _, hF, _, _⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  obtain ⟨hTS', hIn'⟩ := lane_mem hx hTS hIn hk hs (fun a h ↦ (hnone a h).elim) hm.df
  obtain ⟨hrwc, h8c, hml, -⟩ := lane_bounds hx hTS
  have hg := hx.geom
  have htr0 : 0 < x.c.tileRows := hg.2.1
  have htrl : x.c.tileRows < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set lane := (g 47).toNat with hl
  have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hlc : lane < x.c.chunk := by omega
  have hcL : x.c.chunk ≤ 8 * l.2 := by omega
  have hmL : msgIdx x (g 30).toNat lane 0 < x.c.msgLen := by omega
  have hnwT : (g 54).toNat + 8 * x.c.chunk ≤ 2 ^ 64 := by rw [e54]; omega
  have hfill' : Filled x (g 54) (g 30).toNat lane st'.data.dmem :=
    Filled.keep (j := lane) hfill hs (fun a h ↦ (hnone a h).elim) (Nat.mod_eq_of_lt hlane) (by omega)
      (le_refl _) hnwT
  have e56 : g' 56 = g 54 + BitVec.ofNat 64 (8 * (0 * x.c.rowWords + lane)) := by
    show g 48 = _; rw [e48, e55, Nat.zero_mul, Nat.zero_add]
  have e58 : g' 58 = x.c.msg + BitVec.ofNat 64 (8 * msgIdx x (g 30).toNat lane 0) := by
    show (Sym.var 34).eval env + (Sym.bin .mul .W64 _ (.lit 8)).eval env = _
    rw [mul_eval hE lit_eval, Nat.mul_comm, show (Sym.var 34).eval env = x.c.msg from hVG.2.2.2.2.2.1]
  have hb14 : (c240.regions g')[14]? = some (g' 56, 8) := rfl
  have hb15 : (c240.regions g')[15]? = some (g' 58, 8) := rfl
  refine ⟨g', lane_edge hA hm hpc hok (by
      have cov := lane_cov
      simp only [Bool.and_eq_true] at cov
      exact cov.1.1.1.1.1.1.1.1.2) rfl (fun a h ↦ (hnone a h).elim) ?_
    (fun q hq ↦ aliasesV_eval (k := k) (c := c240) (g' := g') hx rfl hHG hVG hTS'.2.2.2.2.2.1 q
      (by rw [show c240.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ by simp [c240, base] at hq) ⟨⟨hTS', h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn',
      hle, e54, hfill'⟩, hp', 0, htr0, e56, e58, ?_, ?_, fun r h ↦ absurd h (Nat.not_lt_zero _)⟩, rfl⟩
  · refine fresh_lane hx (B := c240) (g := g') rfl hHG hVG (g17_eq hA : g 17 = x.fb)
      (hA.fixed.regs .rdi : g 5 = _) e18 e19 hk' hIn' (p := 14) (le_refl _)
      (fun r h ↦ List.mem_append_left _ h) (fun r hr b n hb ↦ ?_)
      (fun r r2 b b2 hne' hr hr2 hb hb2 hb1 hb2' ↦ ?_)
    · have h16 := regions_lt hb
      have : c240.rs.length = 16 := rfl
      rcases (show r = 14 ∨ r = 15 by omega) with rfl | rfl
      · rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inl ⟨by decide, rfl, lane, by omega, by rw [e56, e54, Nat.zero_mul, Nat.zero_add]⟩
      · rw [hb15, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inr ⟨by decide, by decide, rfl, msgIdx x (g 30).toNat lane 0, by omega, e58⟩
    · have : c240.born = [14] := rfl
      rw [this, List.mem_singleton] at hb1 hb2'
      exact absurd (hb1.trans hb2'.symm) hne'
  · show g 49 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - (0 * x.c.rowWords + lane)))
    rw [e49]
    congr 1
    omega
  · have htrc : x.c.tileRows ≤ x.c.chunk := by
      rw [hg.2.2.2.1]; exact Nat.le_mul_of_pos_right _ (by omega)
    show BitVec.ofNat 64 m8 + g 36 * BitVec.ofNat 64 8 = _
    rw [h36, ofNat_mul_ofNat, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show m8 + x.c.tileRows * 8 = 8 * (x.c.tileRows - 1 - 0) + 2 ^ 64 by unfold m8; omega, Nat.add_mod_right]

end

end ProverX64V3Clmul.Ntt.Transpose
