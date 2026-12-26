module

public import ProverX64V3Clmul.Ntt.Transpose.MsgCopy
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a message lane's next row

`msg_next`: from `c240` to `c240`, the row copied.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

variable [Host] {k : Nat} {x : Ctx}

/-- **A message lane's next row** (`c240` to `c240`), its row `r` copied. -/
theorem msg_next (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g st (rtRel x.Rel)) (hPL : PL x g st.data)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {st' : MachineState}
    (hm : Match (c240.envAt k g st.data) w240.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + 240))
    (hW : ∀ a, InLim (c240.envAt k g st.data) [(14, 0, 8)] a → InRange (g 54) (8 * x.c.chunk) a)
    (hp' : x.c.pad ≤ (g 47).toNat) {r : Nat} (hr : r + 1 < x.c.tileRows)
    (e56 : g 56 = g 54 + BitVec.ofNat 64 (8 * (r * x.c.rowWords + (g 47).toNat)))
    (e58 : g 58 = x.c.msg + BitVec.ofNat 64 (8 * msgIdx x (g 30).toNat (g 47).toNat r))
    (e57 : g 57 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - (r * x.c.rowWords + (g 47).toNat))))
    (e59 : g 59 = BitVec.ofNat 64 (8 * (x.c.tileRows - 1 - r)))
    (hR' : Rows x (g 54) (g 30).toNat (g 47).toNat (r + 1) st'.data.dmem)
    (hF' : Filled x (g 54) (g 30).toNat (g 47).toNat st'.data.dmem) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 ∧
      (g' 57).toNat < (g 57).toNat := by
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, -⟩ := hPL
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, -, -⟩ := hTS0
  let env := c240.envAt k g st.data
  let g' := gOf σ240n env
  have hok := w240_2
  have hwi : writesWithin w240.S1 [(14, 0, 8)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwi
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hcw : ∀ a, InRange (g 54) (8 * x.c.chunk) a → InRange (lineBlock l).1 (lineBlock l).2 a :=
    fun a h ↦ by rw [e54] at h; exact InRange.mono h (by unfold lineBlock lineBytes; dsimp only; omega)
  obtain ⟨hTS', hIn'⟩ := lane_mem hx hTS hIn hk hs (fun a h ↦ hcw a (hW a h)) hm.df
  obtain ⟨hrwc, h8c, hml, -, -, ht, hmlen⟩ := lane_bounds hx hTS
  have hg := hx.geom
  set lane := (g 47).toNat with hl
  set t := (g 30).toNat with htd
  have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hcL : x.c.chunk ≤ 8 * l.2 := by omega
  have hnwT : (g 54).toNat + 8 * x.c.chunk ≤ 2 ^ 64 := by rw [e54]; omega
  have hs1 : (r + 1) * x.c.rowWords = r * x.c.rowWords + x.c.rowWords := Nat.succ_mul _ _
  have hr1' : (r + 1) * x.c.rowWords + lane < x.c.chunk := row_lt hg hr hlane
  have hmi := msgIdx_lt (t := t) (r := r + 1) hp' hlane ht hmlen
  have hmi' : msgIdx x t lane (r + 1) = msgIdx x t lane r + 1 := by unfold msgIdx; omega
  have e56' : g' 56 = g 54 + BitVec.ofNat 64 (8 * ((r + 1) * x.c.rowWords + lane)) := by
    show g 37 * BitVec.ofNat 64 8 + (g 56 + BitVec.ofInt 64 0) = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e56, h37, ofNat_mul_ofNat, BitVec.add_comm,
      BitVec.add_assoc, ← BitVec.ofNat_add, hs1]
    congr 2
    omega
  have e58' : g' 58 = x.c.msg + BitVec.ofNat 64 (8 * msgIdx x t lane (r + 1)) := by
    have hb15e : env.regions[15]? = some (g 58, 8) := rfl
    show env.base 15 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb15e, e58, hmi', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_succ]
  have e57' : g' 57 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - ((r + 1) * x.c.rowWords + lane))) := by
    show g 57 - g 37 * BitVec.ofNat 64 8 = _
    rw [hs1] at hr1' ⊢
    rw [e57, h37, ofNat_mul_ofNat, ofNat_sub_ofNat (by omega) (by omega)]
    congr 1
    omega
  have e59' : g' 59 = BitVec.ofNat 64 (8 * (x.c.tileRows - 1 - (r + 1))) := by
    show v59S2.eval env = _
    rw [show v59S2.eval env = BitVec.ofNat 64 (8 * (x.c.tileRows - 1 - r) - 8) from
      addLit_eval (show (Sym.var 59).eval env = _ from e59) (c := 8) rfl (by omega)]
    congr 1
    omega
  have hb14 : (c240.regions g')[14]? = some (g' 56, 8) := rfl
  have hb15 : (c240.regions g')[15]? = some (g' 58, 8) := rfl
  refine ⟨g', lane_edge hA hm hpc hok (by
      have cov := lane_cov
      simp only [Bool.and_eq_true] at cov
      exact cov.2) rfl
    (fun a h ↦ (hR.linesOut hx.tlsT (hcw a (hW a h))).elim .inl .inr) ?_
    (fun q hq ↦ aliasesV_eval (k := k) (c := c240) (g' := g') hx rfl hHG hVG hTS'.2.2.2.2.2.1 q
      (by rw [show c240.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ by simp [c240, base] at hq) ⟨⟨hTS', h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn',
      hle, e54, hF'⟩, hp', r + 1, hr, e56', e58', e57', e59', hR'⟩, rfl, ?_⟩
  · refine fresh_lane hx (B := c240) (g := g') rfl hHG hVG (g17_eq hA : g 17 = x.fb)
      (hA.fixed.regs .rdi : g 5 = _) e18 e19 hk' hIn' (p := 14) (le_refl _)
      (fun r h ↦ List.mem_append_left _ h) (fun r' hr' b n hb ↦ ?_)
      (fun r' r2 b b2 hne' _ _ hb hb2 hb1 hb2' ↦ ?_)
    · have h16 := regions_lt hb
      have : c240.rs.length = 16 := rfl
      rcases (show r' = 14 ∨ r' = 15 by omega) with rfl | rfl
      · rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inl ⟨by decide, rfl, (r + 1) * x.c.rowWords + lane, by omega, by rw [e56', e54]⟩
      · rw [hb15, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inr ⟨by decide, by decide, rfl, msgIdx x t lane (r + 1), by omega, e58'⟩
    · have : c240.born = [14] := rfl
      rw [this, List.mem_singleton] at hb1 hb2'
      exact absurd (hb1.trans hb2'.symm) hne'
  · rw [e57', e57, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    rw [hs1] at hr1' ⊢
    omega

end

end ProverX64V3Clmul.Ntt.Transpose
