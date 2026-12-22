module

public import ProverAsm.Witness.X64.Tramp.Fc.Calls
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: a task's allocations

`head_c49`: from the task loop's head, the call of `calloc` for the task's inputs reaches `c49`,
with the inputs' block (ghost `32`) the trampoline's newest, or `0` (a failed allocation, which the
walk from `c49` takes to `handle_error`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A block of `102400` bytes the trampoline allocated at `p` (`0` for a failure), the runtime now
with it on top of the blocks `bs`. -/
def Alloc [Kraken.Labels] (x : Ctx) (p : BitVec 64) (bs : List (BitVec 64 × Nat)) (d : DataMem) :
    Prop :=
  (p = 0 ∧ x.RtNow bs d) ∨
    (p ≠ 0 ∧ Mapped d p 102400 ∧ NoWrap p 102400 ∧ x.RtNow ((p, 102400) :: bs) d)

/-- At `c49`: the head's facts, the inputs' allocation. -/
def P49 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start (g 25).toNat d.dmem ∧ d.df = false ∧
    Alloc x (g 32) [] d.dmem

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte the cut's walk wrote in the frame region is on the claim's stack. -/
theorem Ok.frameLim (hx : Ok x) {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64}
    (h20 : g 20 = x.fr - 8#64) {d : MachineData} {lo hi : Nat} (hhi : hi ≤ 1416) {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(4, lo, hi)] a) : scratchRet x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  have : (c.regions g)[4]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs] at this
  simp only [rs9, rs6, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  exact hx.frameIn (b := b) (by rw [← this.1, h20]) (lo := lo) (hi := hi) hhi h1 h2

/-- The ghosts after a call with the result `(.rax, j)` and no other: the others as before. -/
theorem gC_other {env : Env} {d : MachineData} {j i : Nat} (h : i ≠ j) :
    gC [] [(.rax, j)] [] env d i = env.vars i := by
  simp only [gC_rax, h, ↓reduceIte, sv, List.lookup, Option.getD_none]
  rfl

/-- **The inputs' allocation**: from the head, the call of `calloc` reaches `c49`. -/
theorem head_c49 (hp : Placed code k) (hx : Ok x) (hcal : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hh x) c49 (P49 x) g' st') st := by
  obtain ⟨hb, ht, hrt, hext, hdf⟩ := hA.p
  have f20 := hb.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := head.envAt k g st.data
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ wHead_regs.1]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 20) (n := 1416) rfl, f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8)]) wHead_within
  have hWs : ∀ a, InLim env [(4, 0, 8)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.frameLim (c := head) rfl f20 (by decide) h
  have hwr : (g 25).toNat ≤ x.written := by have := ht.2.1; have := hx.inside; omega
  have hrt1 := hrt.frame (hm.kept_ro hA.wf) hW fun a h ↦ hx.stackOff (hWs a h)
  have hext1 := hext.frame hwr hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h)
  have eg : ∀ d i, i ≠ 32 → gC [] [(.rax, 32)] [] env d i = g i := fun d i h ↦ gC_other h
  have hrdi : NativeRustcX64.reg st1.data .rdi = 102400#64 := hm.regs .rdi _ wHead_regs.2.1
  have hrsi : NativeRustcX64.reg st1.data .rsi = 1#64 := hm.regs .rsi _ wHead_regs.2.2
  have hpc' : Stop.Ok env k st1 (.call "calloc" c49.i) := hpc
  refine (calloc_call (A := head) (B := c49) (σc := []) (j := 32) (lim := [(4, 0, 8)])
    (S := wHead.S0) (H' := Hh x) (P' := P49 x) hx hcal hA rfl rfl hb hm hpc' hrsp hrdi hrsi hrt1
    (hm.df.trans hdf) wHead_call rfl rfl rfl (by decide) (fun _ _ ↦ rfl) (fun d a h ↦ ?_)
    fun st2 hres ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) wHead_cov h)
    · refine .inr (.inl ?_)
      show x.Exts x.start (gC [] [(.rax, 32)] [] env d 25).toNat a
      rw [eg d 25 (by decide)]
      exact h
  · obtain ⟨halloc, hs2, -, hdf2⟩ := hres
    obtain ⟨⟨f20', f21⟩, f26, f22, f23, f24, f28⟩ := hb
    have e := eg st2.data
    refine ⟨⟨⟨(e 20 (by decide)).trans f20', (e 21 (by decide)).trans f21⟩,
      (e 26 (by decide)).trans f26, (e 22 (by decide)).trans f22, (e 23 (by decide)).trans f23,
      (e 24 (by decide)).trans f24, (e 28 (by decide)).trans f28⟩, ?_, ?_, hdf2, ?_⟩
    · rw [TaskG, e 25 (by decide), e 29 (by decide)]
      exact ht
    · rw [e 25 (by decide)]
      refine hext1.frame hwr hs2 fun a h hin ↦ ?_
      have ho := hx.extOff a hin
      rcases h with h | h | h
      · exact ho.2.1 h
      · have := hx.extMapped
        obtain ⟨i, hi, rfl⟩ := Tramp.eq_add_of_inRange hin
        unfold Unm at h
        have hm0 := this i hi
        rw [Option.isNone_iff_eq_none.mp h] at hm0
        cases hm0
      · exact ho.1 (hx.callee_out hrsp h).1
    · have e32 : gC [] [(.rax, 32)] [] env st2.data 32 = NativeRustcX64.reg st2.data .rax := by
        simp [gC_rax, NativeRustcX64.reg]
      rw [Alloc, e32]
      rcases halloc with ⟨h0, hr⟩ | ⟨hne, hm', hnw, -, hr⟩
      · exact .inl ⟨h0, hr⟩
      · exact .inr ⟨hne, hm', hnw, hr⟩

end

end

end ProverAsm.Witness.X64.Tramp.Fc
