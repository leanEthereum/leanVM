module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Div

/-!
# A ghost no cut mentions: a division's quotient and remainder

`step_div` and `step_divRM` (`Elf.X64.Sym.Div`) state a `div`'s results as two variables of the
environment, which at a cut are its ghosts. A state that does not read variable `j` (`stFree`: no
symbolic value of it reads `.var j`) describes the machine whatever `j`'s value (`Match.vars`); the same
for the return address (`Match.ret`, `j = none`), so that a block reached from calls that return to
different places can be walked on its own (`panic_walk`). A cut that does not mention ghost `j` (no
region's base is `j`, and `stFree`: no symbolic value of its state reads `.var j`) holds with ghost `j`
set to any value (`At2.update`), its facts and its heap part given there. So before a walk that reaches a
division, the cut's ghosts for the quotient and the remainder are set to them, and the walk goes on from
the state `step_div` leaves (`afterDiv`), in the same environment.
-/

namespace NativeRustcX64.Sym

/-! ## A variable the state does not read -/

@[expose] public section

mutual
/-- `s` does not read variable `j` (`none`: the return address). -/
def symFree (j : Option Nat) : Sym → Bool
  | .var i => some i != j
  | .retAddr => j.isSome
  | .loadx _ _ idx _ => symFree j idx
  | .bin _ _ a b => symFree j a && symFree j b
  | .un _ _ a => symFree j a
  | .tern _ _ a b c => symFree j a && symFree j b && symFree j c
  | .ite c a b => sboolFree j c && symFree j a && symFree j b
  | _ => true

/-- `b` does not read variable `j` (`none`: the return address). -/
def sboolFree (j : Option Nat) : SBool → Bool
  | .not b => sboolFree j b
  | .and b c => sboolFree j b && sboolFree j c
  | .or b c => sboolFree j b && sboolFree j c
  | .beq b c => sboolFree j b && sboolFree j c
  | .ite c a b => sboolFree j c && sboolFree j a && sboolFree j b
  | .cmp _ _ a b => symFree j a && symFree j b
  | .msb _ a => symFree j a
  | _ => true
end

/-- An optional boolean does not read variable `j`. -/
def optFree (j : Option Nat) : Option SBool → Bool
  | some b => sboolFree j b
  | none => true

/-- **No symbolic value of `S` reads variable `j`** (`none`: the return address). -/
def stFree (j : Option Nat) (S : SState) : Bool :=
  S.regs.all (fun o => o.all (symFree j)) && optFree j S.flags.cf && optFree j S.flags.zf &&
    optFree j S.flags.sf && optFree j S.flags.of && S.mem.all (fun w => symFree j w.v) &&
    S.bounds.all (fun p => symFree j p.1) && S.aliases.all (fun p => symFree j p.1) &&
    S.known.all (fun w => symFree j w.v) && S.vregs.all (fun p => p.2.all (symFree j))

end

public section

variable [Kraken.Labels] {env : Env} {v : Nat → BitVec 64} {j : Option Nat} {ra : BitVec 64}

/-- The variables and the return address agree but at `j`. -/
def VarsAgree (env : Env) (v : Nat → BitVec 64) (ra : BitVec 64) (j : Option Nat) : Prop :=
  (∀ i, some i ≠ j → v i = env.vars i) ∧ (j.isSome → ra = env.ret)

mutual
theorem eval_free (hv : VarsAgree env v ra j) :
    ∀ s : Sym, symFree j s = true → s.eval { env with vars := v, ret := ra } = s.eval env
  | .lit _, _ => rfl
  | .reg _, _ => rfl
  | .var i, h => hv.1 i (by simpa [symFree] using h)
  | .ptr _ _, _ => rfl
  | .label _, _ => rfl
  | .load _ _ _, _ => rfl
  | .loadx r off idx n, h => by
    simp only [symFree] at h
    simp only [Sym.eval]
    rw [eval_free hv idx h]
    rfl
  | .retAddr, h => hv.2 (by simpa [symFree] using h)
  | .vreg _ _, _ => rfl
  | .bin op w a b, h => by
    simp only [symFree, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [eval_free hv a h.1, eval_free hv b h.2]
  | .un op w a, h => by
    simp only [symFree] at h
    simp only [Sym.eval]
    rw [eval_free hv a h]
  | .tern op w a b c, h => by
    simp only [symFree, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [eval_free hv a h.1.1, eval_free hv b h.1.2, eval_free hv c h.2]
  | .ite c a b, h => by
    simp only [symFree, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [evalB_free hv c h.1.1, eval_free hv a h.1.2, eval_free hv b h.2]

theorem evalB_free (hv : VarsAgree env v ra j) :
    ∀ b : SBool, sboolFree j b = true → b.eval { env with vars := v, ret := ra } = b.eval env
  | .lit _, _ => rfl
  | .not b, h => by
    simp only [sboolFree] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h]
  | .and b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h.1, evalB_free hv c h.2]
  | .or b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h.1, evalB_free hv c h.2]
  | .beq b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h.1, evalB_free hv c h.2]
  | .ite c a b, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv c h.1.1, evalB_free hv a h.1.2, evalB_free hv b h.2]
  | .cmp op w a b, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [eval_free hv a h.1, eval_free hv b h.2]
  | .msb w a, h => by
    simp only [sboolFree] at h
    simp only [SBool.eval]
    rw [eval_free hv a h]
  | .flagCF, _ => rfl
  | .flagZF, _ => rfl
  | .flagSF, _ => rfl
  | .flagOF, _ => rfl
end

theorem optFree_eval (hv : VarsAgree env v ra j) {o : Option SBool} (h : optFree j o = true)
    {b : SBool} (hb : o = some b) : b.eval { env with vars := v, ret := ra } = b.eval env := by
  subst hb
  exact evalB_free hv b h

omit [Kraken.Labels] in
theorem findWrite_mem {r i : Nat} :
    ∀ {ws : List Write} {s : Sym} {t : Nat}, findWrite r i ws = some (s, t) → ∃ w ∈ ws, w.v = s
  | [], _, _, h => by cases h
  | w :: ws, s, t, h => by
    unfold findWrite at h
    split at h
    · cases h
      exact ⟨w, List.mem_cons_self, rfl⟩
    · obtain ⟨w', hw', he⟩ := findWrite_mem h
      exact ⟨w', List.mem_cons_of_mem _ hw', he⟩

omit [Kraken.Labels] in
theorem vlaneAt_free {ls : List Sym} (h : ls.all (symFree j) = true) (i : Nat) :
    symFree j (vlaneAt ls i) = true := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD]
  cases hg : ls[i]? with
  | none => rfl
  | some s => exact List.all_eq_true.mp h s (List.mem_of_getElem? hg)

/-- **A state that does not read variable `j` describes the machine for any value of it** (`j =
none`: any return address). -/
theorem Match.vars {S : SState} {m : MachineData} (hm : Match env S m) (hS : stFree j S = true)
    (hv : VarsAgree env v ra j) : Match { env with vars := v, ret := ra } S m := by
  simp only [stFree, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hcf⟩, hzf⟩, hsf⟩, hof⟩, hmem⟩, hbd⟩, hal⟩, hkn⟩, hvr⟩ := hS
  refine ⟨fun r s h => ?_, ?_, hm.regions, fun r b n hb i hi => ?_, hm.labels, fun x n h => ?_,
    fun x r o h => ?_, hm.outside, fun w hw i hi => ?_, hm.roRegions, fun r ls h => ?_, hm.df⟩
  · have hs : symFree j s = true := by
      unfold SState.reg at h
      cases hg : S.regs[r.idx]? with
      | none => rw [hg] at h; cases h
      | some o =>
        rw [hg] at h
        have := hr o (List.mem_of_getElem? hg)
        simp only [Option.getD_some] at h
        subst h
        simpa using this
    rw [hm.regs r s h, eval_free hv s hs]
  · obtain ⟨h1, h2, h3, h4⟩ := hm.flags
    exact ⟨fun b hb => (h1 b hb).trans (optFree_eval hv hcf hb).symm,
      fun b hb => (h2 b hb).trans (optFree_eval hv hzf hb).symm,
      fun b hb => (h3 b hb).trans (optFree_eval hv hsf hb).symm,
      fun b hb => (h4 b hb).trans (optFree_eval hv hof hb).symm⟩
  · rw [hm.mem r b n hb i hi]
    unfold memByte
    cases hf : findWrite r i S.mem with
    | none => rfl
    | some p =>
      obtain ⟨s, t⟩ := p
      obtain ⟨w, hw, rfl⟩ := findWrite_mem hf
      simp only
      rw [eval_free hv w.v (hmem w hw)]
  · rw [eval_free hv x (hbd _ h)]; exact hm.bounds x n h
  · rw [eval_free hv x (hal _ (mem_of_lookup h))]; exact hm.aliases x r o h
  · rw [eval_free hv w.v (hkn w hw)]; exact hm.known w hw i hi
  · intro i hi
    rw [eval_free hv _ (vlaneAt_free (List.all_eq_true.mpr (hvr _ (Cfg.vlookup_mem h))) i)]
    exact hm.vregs r ls h i hi

/-- **A state that does not read the return address describes the machine for any.** -/
theorem Match.ret {S : SState} {m : MachineData} (hm : Match env S m) (hS : stFree none S = true) :
    Match { env with ret := ra } S m :=
  Match.vars (v := env.vars) hm hS ⟨fun _ _ => rfl, fun h => absurd h (by simp)⟩

end

/-! ## A block walked on its own

A call's leaf needs the environment's return address to be the call's (`Stop.RetOk`), so a walk reaching
calls that return to different places does not go through. A panic's block, reached from many cuts, is a
cut of its own (the walks stop at its start) and is walked in the environment with its call's return
address (`panic_walk`). -/

public section
variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {env : Env}

/-- **A block whose only leaf calls `l`**, from a state that does not read the return address, reaches
`l`. -/
theorem panic_walk (hp : Placed code k) (hwf : env.WFRo) {S : SState} (hS : stFree none S = true)
    {j r : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code jt cuts j S = some [⟨cs, S', .call l r⟩]) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hm : Match env S st.data) :
    Eventually (step1 Host.exe) (fun s => s.pc = Kraken.Labels.label! l) st :=
  walk_then (env := { env with ret := (Host.addrOf (k + r)).toBitVec }) hp hw
    ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩ ⟨rfl, trivial⟩ hpc (Match.ret hm hS)
    ⟨fun _ ⟨_, _, hpc'⟩ => .done _ hpc'.1, trivial⟩

end

namespace Cfg

@[expose] public section

/-- The ghosts `g` with ghost `j` set to `x`. -/
def setG (g : Nat → BitVec 64) (j : Nat) (x : BitVec 64) (i : Nat) : BitVec 64 := if i = j then x else g i

theorem setG_ne {g : Nat → BitVec 64} {j i : Nat} {x : BitVec 64} (h : i ≠ j) : setG g j x i = g i :=
  ite_eq_right_iff.mpr fun h' => absurd h' h

theorem setG_eq {g : Nat → BitVec 64} {j : Nat} {x : BitVec 64} : setG g j x j = x :=
  ite_eq_left_iff.mpr fun h => absurd rfl h

end

public section

/-- A directive of the placed code is an infix of the program. -/
theorem placed_infix [Host] {code : List Directive} {k i : Nat} (hp : Placed code k) {d : Directive}
    (h : code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) :=
  List.IsInfixAt.trans (List.isInfixAt_iff_getElem?.mpr fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    simpa using h) hp.1 (List.cons_ne_nil _ _)

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {j : Nat} {x : BitVec 64}
  {rel : Option (BitVec 64 → Prop)}

omit [Host] in
theorem regions_setG (hrs : ∀ p ∈ c.rs, p.1 ≠ j) : c.regions (setG g j x) = c.regions g :=
  List.map_congr_left fun p hp => by rw [setG_ne (hrs p hp)]

/-- The cut's environment with ghost `j` set: its variables, the rest as before. -/
theorem envAt_setG (hrs : ∀ p ∈ c.rs, p.1 ≠ j) (d : MachineData) :
    c.envAt k (setG g j x) d = { c.envAt k g d with vars := setG g j x } := by
  unfold Cut.envAt Cut.env Env.ofMachine
  rw [regions_setG hrs]

/-- **A cut that does not mention ghost `j` holds with it set to any value**, its facts and its heap
part given there. -/
theorem At2.update (hA : At2 k m0 fsz Out H c P g st rel) (hj : 18 ≤ j) (hrs : ∀ p ∈ c.rs, p.1 ≠ j)
    (hS : stFree (some j) c.S = true) (hH : ∀ a, H (setG g j x) a ↔ H g a)
    (hP : P (setG g j x) st.data) : At2 k m0 fsz Out H c P (setG g j x) st rel := by
  have he := envAt_setG (c := c) (k := k) (g := g) (x := x) hrs st.data
  have hv : VarsAgree (c.envAt k g st.data) (setG g j x) (c.envAt k g st.data).ret (some j) :=
    ⟨fun i hi => setG_ne fun h => hi (congrArg some h), fun _ => rfl⟩
  have hwf := hA.wf
  refine ⟨hA.pc, hA.fixed.of_low fun i hi => setG_ne (by omega), ?_, ?_, hA.kept, ?_,
    ?_, ?_, hP⟩
  · rw [he]; exact ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩
  · rw [he]; exact Match.vars hA.m hS hv
  · rw [he]
    exact hA.frame.mono fun a h => h.imp id fun h => h.imp (hH a).mpr id
  · rw [regions_setG hrs]; exact hA.outer
  · rw [regions_setG hrs]; exact hA.born

end

end Cfg

end NativeRustcX64.Sym
