module

public import ProverX64V3Clmul.Ntt.Transpose.CopyBlock
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the stream copy out's last `memcpy`

`last_call`: the last `memcpy` copies the rest's bytes past its 64-byte blocks, to `c354` with the
whole tile in the output (`P30`). `c322_step`: after the first `memcpy`, the last one when the rest has
no block, else the blocks' loop (`c334`) with none copied.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The last `memcpy`**, from a cut `A` with the tile's bytes up to the rest's blocks in the output:
the rest's last `restOf % 64` bytes, to `c354` with the whole tile there. -/
theorem last_call (hx : Ok x) (hcpy : MemcpySpec x.S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) A P g st (rtRel x.Rel)) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" 354)) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A c354 14 S lim [] [] = true)
    (hcov : ∀ d : MachineData, ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ Hd x g a →
      InLim (c354.envAt k (gC [] [] [] (A.envAt k g st.data) d) d) c354.dirty a ∨
        Hd x (gC [] [] [] (A.envAt k g st.data) d) a ∨ x.Out a ∨ Unm x.m0 a) {v : Sym}
    (hregs : S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (vLastS v 44) ∧
      S.reg .rsi = some (vLastS v 54) ∧ S.reg .rdx = some vTailS)
    (hv : v.eval (A.envAt k g st.data) = BitVec.ofNat 64 (blocksOf x g))
    (h60 : g 60 = BitVec.ofNat 64 (fstOf x g)) (h61 : g 61 = BitVec.ofNat 64 (restOf x g))
    (hrsp : rspOf st1.data = x.fb) (hP1 : PC x g st1.data (fstOf x g + blocksOf x g))
    (hreg : ∀ r b m, (A.envAt k g st.data).regions[r]? = some (b, m) → ∀ i < m,
      ¬ InRange (x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 (fstOf x g + blocksOf x g))
        (restOf x g % 64) (b + BitVec.ofNat 64 i) ∧
        (r ∈ A.born → ¬ scratchRet x.m0 x.n (b + BitVec.ofNat 64 i))) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k x.m0 176 x.Out (Hd x) c354 (P30 x) g' st2
        (rtRel x.Rel)) st1 := by
  let env := A.envAt k g st.data
  obtain ⟨⟨hHG, hVG, -⟩, -⟩ := id hP1
  obtain ⟨hB, -, -, hle, hlt, h8, hsum, hb64, -⟩ := hP1.counts hx
  have e44 : (Sym.var 44).eval env = x.c.outAddr (g 30).toNat 0 := hVG.2.2.2.2.2.2.2.2
  have hlast : ∀ base, (vLastS v base).eval env =
      (Sym.var base).eval env + BitVec.ofNat 64 (fstOf x g + blocksOf x g) := fun base ↦ by
    rw [vLast_eval (n1 := fstOf x g) hv h60 hb64 hlt (by omega), Nat.add_comm]
  refine copy_call hx hcpy hA hm hpc hok rfl rfl rfl (fun _ ↦ rfl) (o := fstOf x g + blocksOf x g)
    (n := restOf x g % 64) (by omega) hrsp ?_ ?_ ?_ hP1 hreg hcov
    (fun d hmo q hq ↦ aliasesV_eval (c := c354) hx rfl hHG hVG hmo q
      (by rw [show c354.aliases = aliasesV from rfl] at hq; exact hq))
    (fun d h ↦ by rw [show fstOf x g + blocksOf x g + restOf x g % 64 = 8 * x.c.chunk by omega] at h; exact h)
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hregs.2.1, hlast, e44]
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hregs.2.2.1, hlast]
    rfl
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hregs.2.2.2]
    exact vTail_eval h61 (by unfold restOf; omega) h8

/-- **After the first `memcpy`** (`c322`): the last `memcpy` to `c354` when the rest has no 64-byte
block, else the blocks' loop with none copied. -/
theorem c322_step (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hd x) c322 (P322 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 176 x.Out (Hd x) c354 (P30 x) g' st' (rtRel x.Rel)) ∨
      ∃ g', At2 k x.m0 176 x.Out (Hd x) c334 (P334 x) g' st' (rtRel x.Rel)) st := by
  obtain ⟨hPC, h60, h61⟩ := hA.p
  obtain ⟨⟨hHG, hVG, hlo, hhi, -⟩, -⟩ := id hPC
  obtain ⟨hB, -, -, hle, hlt, h8, hsum, hb64, -⟩ := hPC.counts hx
  let env := c322.envAt k g st.data
  have e17 := g17_eq hA
  have e5 : g 5 = x.a := hA.fixed.regs .rdi
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have hr : restOf x g < 2 ^ 64 := by unfold restOf; omega
  have v66 : (Sym.bin .and .W64 (.var 61) (.lit 18446744073709551552)).eval env =
      BitVec.ofNat 64 (blocksOf x g) := v66_eval (show g 61 = _ from h61) hr
  have cB : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 61) (.lit 18446744073709551552)) (.lit 0)).eval env =
      decide (blocksOf x g = 0) := eq_cond v66 lit_eval (by unfold blocksOf; omega) (by decide)
  refine At2.walk hp hA w322 ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No block: the last `memcpy`.
    have h0 := cond hc.1
    rw [cB] at h0
    simp only [decide_eq_true_eq] at h0
    have hok := w322_0
    have hwi : writesWithin w322.S0 [(0, 0, 8)] = true := by
      simp only [callOk2, Bool.and_eq_true] at hok
      exact hok.1.1.1.1.2
    have hrsp : rspOf st1.data = x.fb := (hm.regs .rsp _ w322_0_regs.1).trans (by
      show env.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := env) (b := g 17) (n := 184) rfl, e17,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    have hP1 : PC x g st1.data (fstOf x g + blocksOf x g) := by
      rw [h0, Nat.add_zero]
      exact hPC.frame hx (c := c322) rfl hle (hm.kept_ro hA.wf) (by decide)
        (hm.sameOutside_within hA.wf hwi) hm.df e17
    refine (last_call hx hcpy hA hm hpc hok (fun d a h ↦ (covered_cov (gC_gok _ [] [] env d) w322_0_cov
      (H' := Hd x (gC [] [] [] env d)) (fun a h ↦ h) a h).imp id .inl) w322_0_regs v66 h60 h61 hrsp hP1
      fun r b m hb i hi ↦ ⟨fun h ↦ ?_, fun h ↦ absurd h List.not_mem_nil⟩).mono fun _ h ↦ .inl h
    rw [h0, Nat.add_zero] at h
    have h' := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
    obtain ⟨j, hj, e⟩ := h'
    refine regs_notOut hx (c := c322) rfl hHG hVG e17 e5 e18 e19 hb i hi ?_
    rw [e, ProverAsm.Runtime.add_ofNat_add]
    exact OutTile.out hx hlo hhi (inRange_self (by omega))
  · -- Blocks: the loop, none copied.
    have h0 := cond hc.1
    rw [cB] at h0
    simp only [decide_eq_false_iff_not] at h0
    have hok := w322_1
    have hwi : writesWithin w322.S1 [] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hk := hm.kept_ro hA.wf
    have hPC' : PC x g st'.data (fstOf x g) := hPC.transOut hx hle hk (hm.sameOutside_within hA.wf hwi)
      (fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil) (fun j h1 h2 ↦ absurd h2 (by omega)) hm.df
    let σ : List (Nat × Sym) := [(67, .bin .add .W64 (.var 44) (.var 60)), (68, .bin .add .W64 (.var 60) (.var 54)),
      (66, v66S), (62, .bin .add .W64 (.var 44) (.var 60)), (63, v63S), (64, v64S), (65, .lit 0)]
    have e67 : gOf σ env 67 = g 44 + BitVec.ofNat 64 (fstOf x g + 64 * 0) := by
      show g 44 + g 60 = _; rw [h60, Nat.mul_zero, Nat.add_zero]
    have e68 : gOf σ env 68 = g 54 + BitVec.ofNat 64 (fstOf x g + 64 * 0) := by
      show g 60 + g 54 = _; rw [h60, Nat.mul_zero, Nat.add_zero, BitVec.add_comm]
    have hb : blocksOf x (gOf σ env) = blocksOf x g := rfl
    have hP' : P334 x (gOf σ env) st'.data := by
      refine ⟨h60, h61, v66, show g 44 + g 60 = _ by rw [h60]; rfl, ?_, ?_, 0, ?_, rfl, e67, e68,
        by rw [Nat.mul_zero, Nat.add_zero]; exact hPC'⟩
      · show BitVec.ofNat 64 32 + (g 60 + g 54) = _; rw [h60]; rfl
      · show BitVec.ofNat 64 32 + (g 60 + g 44) = _; rw [h60]; rfl
      · rw [hb]; unfold blocksOf at *; omega
    have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans hk
    have hal := c334_al (k := k) hx hP'
    refine .done _ (.inr ⟨gOf σ env, copy_edge hA hm hpc hok w322_1_cov rfl
      (fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil)
      (fresh334 (g := gOf σ env) hx hHG hVG e17 e5 e18 e19 hk' (o := fstOf x g + 64 * 0)
        (by rw [Nat.mul_zero, Nat.add_zero]; exact hPC') (by unfold blocksOf restOf at *; omega) e67 e68)
      hal.1 hal.2 hP'⟩)

end

end

end ProverX64V3Clmul.Ntt.Transpose
