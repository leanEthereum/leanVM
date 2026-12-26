module

public import Elf.X64.Sym.Cfg.At2

/-!
# Ghosts a cut does not mention

A symbolic value that mentions no variable `i` with `p i` (`Sym.freeOf p`) has the same value in
two environments whose variables differ only there (`Sym.eval_freeOf`); so does a symbolic state
(`SState.freeOf`, `Match.varsFreeOf`). At a cut whose template mentions none of them, the ghosts may
take other values there (`At2.vars`): what a step beside the walks gives (`step_div`'s quotient
and remainder, the environment's variables).
-/

namespace NativeRustcX64

open Sym

@[expose] public section

mutual

/-- The value mentions no variable `i` with `p i`. -/
def Sym.freeOf (p : Nat → Bool) : Sym → Bool
  | .var i => !p i
  | .loadx _ _ idx _ => idx.freeOf p
  | .bin _ _ a b => a.freeOf p && b.freeOf p
  | .un _ _ a => a.freeOf p
  | .tern _ _ a b c => a.freeOf p && b.freeOf p && c.freeOf p
  | .ite c a b => c.freeOf p && a.freeOf p && b.freeOf p
  | _ => true

/-- The boolean mentions no variable `i` with `p i`. -/
def SBool.freeOf (p : Nat → Bool) : SBool → Bool
  | .not b => b.freeOf p
  | .and b c => b.freeOf p && c.freeOf p
  | .or b c => b.freeOf p && c.freeOf p
  | .beq b c => b.freeOf p && c.freeOf p
  | .ite c a b => c.freeOf p && a.freeOf p && b.freeOf p
  | .cmp _ _ a b => a.freeOf p && b.freeOf p
  | .msb _ a => a.freeOf p
  | _ => true

end

variable [Kraken.Labels] {p : Nat → Bool} {env : Env} {v : Nat → BitVec 64}

mutual

theorem Sym.eval_freeOf (hv : ∀ i, p i = false → v i = env.vars i) :
    ∀ (x : Sym), x.freeOf p = true → x.eval { env with vars := v } = x.eval env
  | .lit _, _ => rfl
  | .reg _, _ => rfl
  | .var i, h => by
    simp only [Sym.freeOf, Bool.not_eq_true'] at h
    exact hv i h
  | .ptr _ _, _ => rfl
  | .label _, _ => rfl
  | .load _ _ _, _ => rfl
  | .loadx r off idx n, h => by
    simp only [Sym.freeOf] at h
    show Env.load _ r (off + (idx.eval _).toNat) n = Env.load _ r (off + (idx.eval _).toNat) n
    rw [Sym.eval_freeOf hv idx h]
    rfl
  | .retAddr, _ => rfl
  | .vreg _ _, _ => rfl
  | .bin op w a b, h => by
    simp only [Sym.freeOf, Bool.and_eq_true] at h
    show op.apply w _ _ = op.apply w _ _
    rw [Sym.eval_freeOf hv a h.1, Sym.eval_freeOf hv b h.2]
  | .un op w a, h => by
    simp only [Sym.freeOf] at h
    show op.apply w _ = op.apply w _
    rw [Sym.eval_freeOf hv a h]
  | .tern op w a b c, h => by
    simp only [Sym.freeOf, Bool.and_eq_true] at h
    show op.apply w _ _ _ = op.apply w _ _ _
    rw [Sym.eval_freeOf hv a h.1.1, Sym.eval_freeOf hv b h.1.2, Sym.eval_freeOf hv c h.2]
  | .ite c a b, h => by
    simp only [Sym.freeOf, Bool.and_eq_true] at h
    show (if _ then _ else _) = (if _ then _ else _)
    rw [SBool.eval_freeOf hv c h.1.1, Sym.eval_freeOf hv a h.1.2, Sym.eval_freeOf hv b h.2]

theorem SBool.eval_freeOf (hv : ∀ i, p i = false → v i = env.vars i) :
    ∀ (x : SBool), x.freeOf p = true → x.eval { env with vars := v } = x.eval env
  | .lit _, _ => rfl
  | .not b, h => by
    simp only [SBool.freeOf] at h
    show (!_) = (!_)
    rw [SBool.eval_freeOf hv b h]
  | .and b c, h => by
    simp only [SBool.freeOf, Bool.and_eq_true] at h
    show (_ && _) = (_ && _)
    rw [SBool.eval_freeOf hv b h.1, SBool.eval_freeOf hv c h.2]
  | .or b c, h => by
    simp only [SBool.freeOf, Bool.and_eq_true] at h
    show (_ || _) = (_ || _)
    rw [SBool.eval_freeOf hv b h.1, SBool.eval_freeOf hv c h.2]
  | .beq b c, h => by
    simp only [SBool.freeOf, Bool.and_eq_true] at h
    show (_ == _) = (_ == _)
    rw [SBool.eval_freeOf hv b h.1, SBool.eval_freeOf hv c h.2]
  | .ite c a b, h => by
    simp only [SBool.freeOf, Bool.and_eq_true] at h
    show (if _ then _ else _) = (if _ then _ else _)
    rw [SBool.eval_freeOf hv c h.1.1, SBool.eval_freeOf hv a h.1.2, SBool.eval_freeOf hv b h.2]
  | .cmp op w a b, h => by
    simp only [SBool.freeOf, Bool.and_eq_true] at h
    show op.apply w _ _ = op.apply w _ _
    rw [Sym.eval_freeOf hv a h.1, Sym.eval_freeOf hv b h.2]
  | .msb w a, h => by
    simp only [SBool.freeOf] at h
    show (low w _).msb = (low w _).msb
    rw [Sym.eval_freeOf hv a h]
  | .flagCF, _ => rfl
  | .flagZF, _ => rfl
  | .flagSF, _ => rfl
  | .flagOF, _ => rfl

end

/-- The state mentions no variable `i` with `p i`. -/
def Sym.SState.freeOf (p : Nat → Bool) (S : SState) : Bool :=
  S.regs.all (fun o => o.all (·.freeOf p)) &&
    [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of].all (fun o => o.all (·.freeOf p)) &&
    S.mem.all (·.v.freeOf p) && S.bounds.all (·.1.freeOf p) && S.aliases.all (·.1.freeOf p) &&
    S.known.all (·.v.freeOf p) && S.vregs.all (fun e => e.2.all (·.freeOf p))

omit [Kraken.Labels] in
theorem findWrite_freeOf {r i : Nat} : ∀ {ws : List Write} {x : Sym} {t : Nat},
    (∀ w ∈ ws, w.v.freeOf p = true) → findWrite r i ws = some (x, t) → x.freeOf p = true
  | [], _, _, _, h => by cases h
  | w :: ws, x, t, hws, h => by
    unfold findWrite at h
    split at h
    · cases h; exact hws w List.mem_cons_self
    · exact findWrite_freeOf (fun w hw => hws w (List.mem_cons_of_mem _ hw)) h

omit [Kraken.Labels] in
theorem vlaneAt_freeOf {ls : List Sym} (h : ls.all (·.freeOf p) = true) (j : Nat) :
    (vlaneAt ls j).freeOf p = true := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD]
  cases hj : ls[j]? with
  | none => rfl
  | some x => exact List.all_eq_true.mp h x (List.mem_of_getElem? hj)

omit [Kraken.Labels] in
theorem lookup_mem {α : Type} [BEq α] [LawfulBEq α] {β : Type} {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨x1, x2⟩ := x
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hx
      cases h
      rw [beq_iff_eq] at hx
      subst hx
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- **A state that mentions none of the changed variables** matches the machine in the changed
environment. -/
theorem Sym.Match.varsFreeOf {S : SState} {m : MachineData} (hm : Match env S m) (hS : S.freeOf p = true)
    (hv : ∀ i, p i = false → v i = env.vars i) : Match { env with vars := v } S m := by
  simp only [SState.freeOf, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨hr, hf⟩, hmem⟩, hb⟩, ha⟩, hk⟩, hvr⟩ := hS
  have hfl : ∀ o ∈ [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of], ∀ b, o = some b →
      b.eval { env with vars := v } = b.eval env := fun o ho b hb => by
    have := hf o ho
    rw [hb] at this
    exact SBool.eval_freeOf hv b this
  refine
    { regs := fun r x h => by
        rw [hm.regs r x h]
        have : x.freeOf p = true := by
          have h' := hr (S.regs[r.idx]?.getD none) (by
            unfold SState.reg at h
            cases hx : S.regs[r.idx]? with
            | none => rw [hx] at h; cases h
            | some o => exact List.mem_of_getElem? hx)
          unfold SState.reg at h
          rw [h] at h'
          exact h'
        exact (Sym.eval_freeOf hv x this).symm
      flags := ⟨fun b h => by rw [hm.flags.1 b h, hfl _ (by simp) b h],
        fun b h => by rw [hm.flags.2.1 b h, hfl _ (by simp) b h],
        fun b h => by rw [hm.flags.2.2.1 b h, hfl _ (by simp) b h],
        fun b h => by rw [hm.flags.2.2.2 b h, hfl _ (by simp) b h]⟩
      regions := hm.regions
      mem := fun r b n hb' i hi => by
        rw [hm.mem r b n hb' i hi]
        unfold memByte
        cases hw : findWrite r i S.mem with
        | none => rfl
        | some q =>
          obtain ⟨x, t⟩ := q
          have hx : x.freeOf p = true := findWrite_freeOf hmem hw
          simp only
          rw [Sym.eval_freeOf hv x hx]
      labels := hm.labels
      bounds := fun x n h => by
        rw [Sym.eval_freeOf hv x (hb _ h)]
        exact hm.bounds x n h
      aliases := fun x r o h => by
        rw [Sym.eval_freeOf hv x (ha _ (lookup_mem h))]
        exact hm.aliases x r o h
      outside := hm.outside
      known := fun w hw i hi => by
        rw [Sym.eval_freeOf hv w.v (hk w hw)]
        exact hm.known w hw i hi
      roRegions := hm.roRegions
      vregs := fun r ls h j hj => by
        rw [hm.vregs r ls h j hj]
        exact (Sym.eval_freeOf hv _ (vlaneAt_freeOf (List.all_eq_true.mpr (hvr _ (Cfg.vlookup_mem h))) j)).symm
      df := hm.df }

end

end NativeRustcX64

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host]

/-- A cut's environment with other ghosts at the same regions. -/
theorem envAt_vars {c : Cut} {k : Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (hr : c.regions g' = c.regions g) :
    c.envAt k g' d = { c.envAt k g d with vars := g' } := by
  unfold Cut.envAt Cut.env
  rw [hr]
  rfl

/-- **Other ghosts at a cut** that mentions none of those that change, nor any as a region's base:
the facts given there. -/
theorem At2.vars {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H c P g st rel)
    {p : Nat → Bool} (hS : c.S.freeOf p = true) (hfix : ∀ i < 18, p i = false)
    (hv : ∀ i, p i = false → g' i = g i) (hbase : c.rs.all (fun q => !p q.1) = true)
    (hH : H g' = H g) (hP : P g' st.data) : At2 k m0 fsz Out H c P g' st rel := by
  have hr : c.regions g' = c.regions g := by
    unfold Cut.regions
    refine List.map_congr_left fun q hq => ?_
    rw [hv q.1 (by simpa using List.all_eq_true.mp hbase q hq)]
  have he := envAt_vars (k := k) (d := st.data) hr
  refine ⟨hA.pc, ⟨fun r => ?_, ?_, ?_⟩, ?_, ?_, hA.kept, ?_, ?_, ?_, hP⟩
  · rw [hv _ (hfix _ (by cases r <;> decide))]; exact hA.fixed.regs r
  · rw [hv 16 (hfix 16 (by decide))]; exact hA.fixed.ret
  · rw [hv 17 (hfix 17 (by decide))]; exact hA.fixed.base
  · rw [he]; exact ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩
  · rw [he]; exact hA.m.varsFreeOf hS fun i hi => hv i hi
  · rw [he, hH]; exact hA.frame
  · rw [hr]; exact hA.outer
  · rw [hr]; exact hA.born

end

end NativeRustcX64.Sym.Cfg
