module

public import Elf.X64.Sym.Cfg.At2

/-!
# A ghost no cut mentions: the divisions' quotient and remainder

`step_div` (`Elf.X64.Sym.Div`) states a `div`'s result as two variables of the environment, which at a
cut are its ghosts. A cut that does not mention ghost `j` (`stFree`: no symbolic value of its state reads
variable `j`, no region's base is `j`) holds with ghost `j` set to any value (`At2.update`). So before a
walk that reaches a division, the cut's ghosts `40` and `41` are set to the quotient and the remainder,
and the walk goes on from the state `step_div` leaves in the same environment.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

mutual
/-- `s` does not read variable `j`. -/
def symFree (j : Nat) : Sym → Bool
  | .var i => i != j
  | .loadx _ _ idx _ => symFree j idx
  | .bin _ _ a b => symFree j a && symFree j b
  | .un _ _ a => symFree j a
  | .tern _ _ a b c => symFree j a && symFree j b && symFree j c
  | .ite c a b => sboolFree j c && symFree j a && symFree j b
  | _ => true

/-- `b` does not read variable `j`. -/
def sboolFree (j : Nat) : SBool → Bool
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
def optFree (j : Nat) : Option SBool → Bool
  | some b => sboolFree j b
  | none => true

/-- No symbolic value of `S` reads variable `j`. -/
def stFree (j : Nat) (S : SState) : Bool :=
  S.regs.all (fun o => o.all (symFree j)) && optFree j S.flags.cf && optFree j S.flags.zf &&
    optFree j S.flags.sf && optFree j S.flags.of && S.mem.all (fun w => symFree j w.v) &&
    S.bounds.all (fun p => symFree j p.1) && S.aliases.all (fun p => symFree j p.1) &&
    S.known.all (fun w => symFree j w.v) && S.vregs.all (fun p => p.2.all (symFree j))

section
variable [Kraken.Labels] {env : Env} {v : Nat → BitVec 64} {j : Nat}

mutual
theorem eval_free (hv : ∀ i, i ≠ j → v i = env.vars i) :
    ∀ s : Sym, symFree j s = true → s.eval { env with vars := v } = s.eval env
  | .lit _, _ => rfl
  | .reg _, _ => rfl
  | .var i, h => hv i (by simpa [symFree] using h)
  | .ptr _ _, _ => rfl
  | .label _, _ => rfl
  | .load _ _ _, _ => rfl
  | .loadx r off idx n, h => by
    simp only [symFree] at h
    simp only [Sym.eval]
    rw [eval_free hv idx h]
    rfl
  | .retAddr, _ => rfl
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

theorem evalB_free (hv : ∀ i, i ≠ j → v i = env.vars i) :
    ∀ b : SBool, sboolFree j b = true → b.eval { env with vars := v } = b.eval env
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

theorem optFree_eval (hv : ∀ i, i ≠ j → v i = env.vars i) {o : Option SBool} (h : optFree j o = true)
    {b : SBool} (hb : o = some b) : b.eval { env with vars := v } = b.eval env := by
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

/-- **A state that does not read variable `j` describes the machine for any value of it.** -/
theorem Match.vars {S : SState} {m : MachineData} (hm : Match env S m) (hS : stFree j S = true)
    (hv : ∀ i, i ≠ j → v i = env.vars i) : Match { env with vars := v } S m := by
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
    rw [eval_free hv _ (vlaneAt_free (List.all_eq_true.mpr (hvr _ (vlookup_mem h))) i)]
    exact hm.vregs r ls h i hi

end

/-- The ghosts `g` with ghost `j` set to `x`. -/
def setG (g : Nat → BitVec 64) (j : Nat) (x : BitVec 64) (i : Nat) : BitVec 64 := if i = j then x else g i

theorem setG_ne {g : Nat → BitVec 64} {j i : Nat} {x : BitVec 64} (h : i ≠ j) : setG g j x i = g i :=
  ite_eq_right_iff.mpr fun h' => absurd h' h

theorem setG_eq {g : Nat → BitVec 64} {j : Nat} {x : BitVec 64} : setG g j x j = x := ite_eq_left_iff.mpr fun h => absurd rfl h

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {j : Nat} {x : BitVec 64}

omit [Host] in
theorem regions_update (hrs : ∀ p ∈ c.rs, p.1 ≠ j) : c.regions (setG g j x) = c.regions g :=
  List.map_congr_left fun p hp => by rw [setG_ne (hrs p hp)]

/-- The cut's environment with ghost `j` set: its variables, the rest as before. -/
theorem envAt_update (hrs : ∀ p ∈ c.rs, p.1 ≠ j) (d : MachineData) :
    c.envAt k (setG g j x) d = { c.envAt k g d with vars := setG g j x } := by
  unfold Cut.envAt Cut.env Env.ofMachine
  rw [regions_update hrs]

/-- **A cut that does not mention ghost `j` holds with it set to any value**, its facts and its heap
part given there. -/
theorem At2.update (hA : At2 k m0 fsz Out H c P g st) (hj : 18 ≤ j) (hrs : ∀ p ∈ c.rs, p.1 ≠ j)
    (hS : stFree j c.S = true) (hH : ∀ a, H (setG g j x) a ↔ H g a)
    (hP : P (setG g j x) st.data) : At2 k m0 fsz Out H c P (setG g j x) st := by
  have he := envAt_update (c := c) (k := k) (g := g) (x := x) hrs st.data
  have hv : ∀ i, i ≠ j → setG g j x i = (c.envAt k g st.data).vars i :=
    fun i hi => setG_ne hi
  have hwf := hA.wf
  refine ⟨hA.pc, hA.fixed.of_low fun i hi => setG_ne (by omega), ?_, ?_, hA.kept, ?_,
    ?_, ?_, hP⟩
  · rw [he]; exact ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩
  · rw [he]; exact Match.vars hA.m hS hv
  · rw [he]
    exact hA.frame.mono fun a h => h.imp id fun h => h.imp (hH a).mpr id
  · rw [regions_update hrs]; exact hA.outer
  · rw [regions_update hrs]; exact hA.born

end

end

end ProverAsm.Commit.X64.Absorb
