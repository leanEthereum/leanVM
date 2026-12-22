module

public import ProverAsm.Witness.X64.Tramp.Run.Steps
public import ProverAsm.Heavy
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a task's end and the return

`c34_step`: at a task's end (`c34`), the loop goes on to the head at the next task, or, after the
claim's last task, to the epilogue (`c846`) with every block of the claim the model's.
`c846_exit`: the epilogue returns, the callee-saved registers kept, memory changed only on the
scratch stack, in the claim's blocks, in the runtime's memory at the entry and where there was no
data memory, the runtime as at the entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- At the epilogue: the claim's blocks done. -/
def P846 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ RtNow x [] d.dmem ∧ ColDone x x.start x.stop d.dmem ∧ d.df = false

/-- The heap part at the epilogue: the claim's blocks. -/
def H846 (x : Ctx) (_ : Nat → BitVec 64) : BitVec 64 → Prop := x.Cols x.start x.stop

/-- The edge from a task's end: the next task and its frame words. -/
def σ34 : List (Nat × Sym) :=
  [(25, .bin .add .W64 (.var 25) (.lit 1)), (29, .bin .add .W64 (.lit 4096) (.var 29)),
   (30, .bin .add .W64 (.lit 18446744073709547520) (.var 30)),
   (31, .bin .add .W64 (.lit 102400) (.var 31))]

/-- What the return leaves: the callee-saved registers, the direction flag clear, the runtime as
at the entry, the claim's blocks the model's, and memory changed only on the scratch stack, in the
claim's blocks, the runtime's memory at the entry and where there was no data memory. -/
def RunPost [Kraken.Labels] (x : Ctx) (m' : MachineData) : Prop :=
  Saved x.m0 m' ∧ m'.df = false ∧ RtNow x [] m'.dmem ∧ ColDone x x.start x.stop m'.dmem ∧
    SameOutside x.m0.dmem m'.dmem
      (fun q ↦ scratch x.m0 x.S q ∨ x.Cols x.start x.stop q ∨ x.σ0.own q ∨ Unm x.m0 q)

section
variable [Host] {k : Nat} {x : Ctx}

/-- The bases of a cut from the head on: its regions' ghosts. -/
theorem base_rs9 {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64} {d : MachineData} :
    (c.envAt k g d).base 4 = g 20 ∧ (c.envAt k g d).base 5 = g 21 ∧
      (c.envAt k g d).base 6 = g 22 ∧ (c.envAt k g d).base 7 = g 23 ∧
      (c.envAt k g d).base 8 = g 24 := by
  have e : ∀ r, (c.envAt k g d).base r = ((rs9[r]?).map (fun p ↦ g p.1)).getD 0 := fun r ↦ by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs, Option.map_map]; rfl
  exact ⟨e 4, e 5, e 6, e 7, e 8⟩

theorem baseAliases_ok {c : Cut2} (hrs : c.rs = rs9) (hal : c.aliases = baseAliases)
    {g : Nat → BitVec 64} {d : MachineData} (h : g 26 = g 21) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, b5, b6, b7, b8⟩ := base_rs9 (k := k) (g := g) (d := d) hrs
  intro q hq
  rw [hal] at hq
  simp only [baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [b5]; exact h
  · rw [b6]; rfl
  · rw [b7]; rfl
  · rw [b8]; rfl

theorem frameAlign_ok (hx : Ok x) {c : Cut2} (hrs : c.rs = rs9) (hb : c.bounds = [frameAlign])
    {g : Nat → BitVec 64} {d : MachineData} (h20 : g 20 = x.fr - 8#64) :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hb] at hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact frameAlign_bv hx ((base_rs9 hrs).1.trans h20)

/-- **A task's end**: the head at the next task, or the epilogue after the claim's last one. -/
theorem c34_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) head (Ph x) g' st' ∧ (g' 25).toNat = (g 25).toNat + 1) ∨
        ∃ g', At2 k x.m0 48 x.Out (H846 x) c846 (P846 x) g' st') st := by
  obtain ⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hrt, hcol, hdf⟩ := hA.p
  have tlt : (g 25).toNat < x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  have hstop : x.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w34 ⟨trivial, trivial, trivial⟩ ?_
  let env := c34.envAt k g st.data
  have e1 : g 25 + 1#64 = BitVec.ofNat 64 ((g 25).toNat + 1) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e25 : gOf σ34 env 25 = BitVec.ofNat 64 ((g 25).toNat + 1) := e1
  have t1 : (gOf σ34 env 25).toNat = (g 25).toNat + 1 := by
    have := ht.2.1
    rw [e25, BitVec.toNat_ofNat]; omega
  have t1' : (gOf σ34 (c34.envAt k g st.data) 25).toNat = (g 25).toNat + 1 := t1
  have e28 : gOf σ34 env 28 = BitVec.ofNat 64 x.stop := f28
  have hcond : ∀ b, CondsOk env [(SBool.cmp .eq .W64 (.bin .add .W64 (.var 25) (.lit 1)) (.var 28), b)] →
      (b = true ↔ (g 25).toNat + 1 = x.stop) := by
    intro b hc
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext,
      Width.bits, BitVec.setWidth_eq] at hc
    have h := hc.1
    change (g 25 + 1#64 == g 28) = b at h
    rw [f28, e1] at h
    have := ht.2.1
    constructor
    · intro hb
      subst hb
      have := congrArg BitVec.toNat (beq_iff_eq.mp h)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hstop] at this
      exact this
    · intro he
      rw [he] at h
      cases b
      · simp at h
      · rfl
  have common : ∀ (st' : MachineState) (S : SState), Match env S st'.data →
      (∀ q, InLim env [(4, 0, 1320)] q →
        scratchRet x.m0 x.S q) → SameOutside st.data.dmem st'.data.dmem (InLim env [(4, 0, 1320)]) →
      RtNow x [] st'.data.dmem ∧ ColDone x x.start ((g 25).toNat + 1) st'.data.dmem ∧
        st'.data.df = false := fun st' S hm hWs hW ↦
    ⟨hrt.frame (hm.kept_ro hA.wf) hW fun a h ↦ hx.stackOff (hWs a h),
      hcol.frame hx (by omega) hW fun a h hin ↦ (hx.colOff a hin).1 (hWs a h), hm.df.trans hdf⟩
  have hWs : ∀ q, InLim env [(4, 0, 1320)] q → scratchRet x.m0 x.S q :=
    fun q h ↦ hx.limFrame (c := c34) rfl f20 h
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the claim's last task: the epilogue
    have hlast := (hcond true hc).mp rfl
    have hok : edgeOk2 σ34 c34 c846 9 w34.S0 [(4, 0, 1320)] = true := by heavy_decide
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) (by heavy_decide)
    obtain ⟨h1, h2, h3⟩ := common st' _ hm hWs hW
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c846) (σ := σ34) (p := 9)
      (lim := [(4, 0, 1320)]) hok (fresh2_none (by decide)) (baseAliases_ok rfl rfl (by
        show g 26 = g 21; rw [f26, f21])) (frameAlign_ok hx rfl rfl f20)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by heavy_decide)
        (H' := H846 x (gOf σ34 env)) fun a h ↦ by
          obtain ⟨t, a1, a2, a3⟩ := h; exact ⟨t, a1, by omega, a3⟩)
      ⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, h1, by rw [← hlast]; exact h2, h3⟩⟩)
  · -- the next task: the head
    have hnext : (g 25).toNat + 1 < x.stop := by
      have h := hcond false hc
      have := ht.2.1
      refine Classical.byContradiction fun hc' ↦ ?_
      exact absurd (h.mpr (by omega)) (by decide)
    have hok : edgeOk2 σ34 c34 head 9 w34.S0 [(4, 0, 1320)] = true := by heavy_decide
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) (by heavy_decide)
    obtain ⟨h1, h2, h3⟩ := common st' _ hm hWs hW
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := head) (σ := σ34) (p := 9)
      (lim := [(4, 0, 1320)]) hok (fresh2_none (by decide)) (baseAliases_ok rfl rfl (by
        show g 26 = g 21; rw [f26, f21])) (frameAlign_ok hx rfl rfl f20)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by heavy_decide)
        (H' := Hh x (gOf σ34 env)) fun a h ↦ by
          obtain ⟨t, a1, a2, a3⟩ := h; exact ⟨t, a1, by have := t1; omega, a3⟩)
      ⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ⟨by have := t1; have := t1'; have := ht.1; omega, by have := t1; have := t1'; omega, ?_, ?_, ?_⟩,
        h1, by rw [t1]; exact h2, h3⟩, t1⟩)
    · rw [t1]
      show 4096#64 + g 29 = _
      rw [ht.2.2.1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [t1]
      show 18446744073709547520#64 + g 30 = _
      rw [ht.2.2.2.1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · rw [t1]
      show 102400#64 + g 31 = _
      rw [ht.2.2.2.2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- **The return**: from the epilogue, the trampoline returns with `RunPost`. -/
theorem c846_exit (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (H846 x) c846 (P846 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ RunPost x st'.data) st := by
  obtain ⟨⟨⟨f20, _⟩, _⟩, hrt, hcol, hdf⟩ := hA.p
  have h17 := g17_of hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w846 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) (by heavy_decide)
  have hso := hm.sameOutside_within hA.wf (lim := []) (by heavy_decide)
  have hk := hm.kept_ro hA.wf
  have none : ∀ a, InLim (c846.envAt k g st.data) [] a → False := fun a ⟨q, hq, _⟩ ↦ by cases hq
  refine .done _ ⟨h1, h2, h3, hm.df.trans hdf, hrt.frame hk hso fun a h ↦ (none a h).elim,
    hcol.frame hx (by have := hx.stopLe; omega) hso fun a h ↦ (none a h).elim, h4.mono ?_⟩
  rintro q (h | h | h | h)
  · rw [List.append_nil] at h
    exact .inl (hx.dirtyScratch (c := c846) rfl rfl h17 f20 h)
  · exact .inr (.inl h)
  · rcases h with h | h | h
    · refine .inl (hx.scratchOf ?_ ?_) <;>
      · have hfr := hx.fr_toNat
        have hlo := hx.lo_toNat
        have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
          simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
        simp only [InRange] at h
        rw [e, BitVec.toNat_sub] at h
        have := q.isLt
        omega
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))

end

end

end ProverAsm.Witness.X64.Tramp.Run
