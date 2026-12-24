module

public import ProverX64V3Clmul.Ntt.Transpose.Facts
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Hole
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: no task

`noTask_post`: with no tile to run (`lo ≥ hi`), the entry's walk returns at once (`wEntry`'s first
leaf): the closure's frame is the only memory it wrote, so `TlmPost` holds with the runtime and the
scratches as they were (`rtStep_of_offRt`), no block newly live (`newLiveIn_of_live`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (rtStep_of_offRt)
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (inRange_one)

public section

/-- **No block newly live** across a step that hands out no block: with every block live in `σ'` live
in `σ` and the lines kept, each block of `σ'` that was a line is still one. -/
theorem newLiveIn_of_live {σ σ' : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat}
    (h : ∀ b ∈ σ'.live, b ∈ σ.live) : NewLiveIn σ σ' T lines lines [] := fun b hb hn ↦
  .inr (hn.resolve_left fun h' ↦ h' (h b hb))

variable [Host] {k : Nat} {x : Ctx}

/-- **A byte the walks write in the frame**, below the return address: on the call's stack, and
among the `n` bytes below the entry's RSP. -/
theorem Ok.frameLim (hx : Ok x) {c : Cut2} (h0 : c.rs[0]? = some (17, 184)) {g : Nat → BitVec 64}
    (hg : g 17 = x.fb) {d : MachineData} {lo hi : Nat} (hhi : hi ≤ 176) {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(0, lo, hi)] a) :
    scratchRet x.m0 x.n a ∧ InRange (stackBelow x.m0 x.n) x.n a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  have hb' : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  dsimp only at h1 h2
  rw [hg] at h1 h2
  obtain ⟨n1, n2, n3⟩ := hx.n_toNat
  have h00 := (hx.frameByte (i := 0) (by decide)).1
  simp only [BitVec.add_zero] at h00
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 176) (Nat.le_trans (Nat.le_add_right _ _) h1) (by omega)
  refine ⟨(hx.frameByte (by omega)).2.1, ?_⟩
  have e := (hx.frameByte (i := i) (by omega)).1
  unfold InRange stackBelow
  rw [show rspOf x.m0 - BitVec.ofNat 64 x.n = x.lo from rfl, BitVec.toNat_sub, e,
    show x.lo.toNat = x.rsp0.toNat - x.n by
      simp only [Ctx.lo]; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
  omega

/-- A byte of the call's stack is off the runtime's state. -/
theorem Ok.offRt (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.n p) :
    OffRt x.σ0 x.T x.tbs x.off x.lines p :=
  ⟨hx.stackNotOwn hp, fun _ hl _ hi h ↦ hx.gotOffStack hl hi (inRange_one.mp h ▸ hp),
    fun i hi hs ↦ hx.scratchOff i hi p hs hp⟩

/-- **No task**: at the entry walk's return leaf, the closure returns meeting `TlmPost`. -/
theorem noTask_post (hx : Ok x) {st' : MachineState}
    (hm : Match (entry.envAt k (g0 x) x.m0) wEntry.S0 st'.data)
    (hc : CondsOk (entry.envAt k (g0 x) x.m0)
      [(.not (.cmp .ult .W64 (.var 4) (.var 3)), true)])
    (hpc : Stop.Ok (entry.envAt k (g0 x) x.m0) k st' (.ret (.var 16))) :
    st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      TlmPost x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st'.data := by
  have hA := entry_at (k := k) hx
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc wEntry_0
  have hwi : writesWithin wEntry.S0 [(0, 0, 176)] = true := by
    have := wEntry_0
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hk := hm.kept_ro hA.wf
  have hf : ∀ a, InLim (entry.envAt k (g0 x) x.m0) [(0, 0, 176)] a → scratchRet x.m0 x.n a ∧
      InRange (stackBelow x.m0 x.n) x.n a :=
    fun a h ↦ hx.frameLim (c := entry) rfl g0_17 (by decide) h
  have hnt : ¬ (reg x.m0 .rsi).toNat < (reg x.m0 .rdx).toNat := by
    have := hc.1
    simp only [SBool.eval, Sym.eval, Bool.not_eq_true'] at this
    intro hlt
    have e : ∀ r : Reg64, r.idx < 18 → (entry.envAt k (g0 x) x.m0).vars r.idx = reg x.m0 r :=
      fun r hr ↦ (entryG_low (labs := gotLabs ["memcpy", "memset"]) hr).trans (fixedG_reg x.m0 176 r)
    rw [show (entry.envAt k (g0 x) x.m0).vars 4 = reg x.m0 .rsi from e .rsi (by decide),
      show (entry.envAt k (g0 x) x.m0).vars 3 = reg x.m0 .rdx from e .rdx (by decide)] at this
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not] at this
    exact this hlt
  have hrt : RtAt x.rt x.σ0 x.m0.dmem := ⟨hx.rtPre.2.1, hx.rtPre.2.2.1, hx.got⟩
  refine ⟨h1, h2, fun t ht1 ht2 ↦ absurd (Nat.lt_of_le_of_lt ht1 ht2) hnt,
    hW.mono fun a h ↦ .inr (.inl (hf a h).2), ⟨x.σ0, x.lines 0, ?_⟩,
    HoleKept.of_sameOutside hW fun a h ↦ hx.stack.2.2.isSome_of_inRange (hf a h).1, h3, hm.df⟩
  rw [Function.update_eq_self]
  exact ⟨rtStep_of_offRt hrt hx.2.2.2.1 hk hW fun p h ↦ hx.offRt (hf p h).1, newLiveIn_of_live fun _ h ↦ h⟩

end

end ProverX64V3Clmul.Ntt.Transpose
