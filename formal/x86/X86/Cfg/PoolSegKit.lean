module

public import X86.Cfg.PoolRelDefs
public import X86.Cfg.ConcLiftSWalk
public import X86.Sym.FsBase
public import X86.Auto.Flags

/-!
# Walks of the pool's local segments as runs of `lstep`

A segment between two sites is a walk of the symbolic executor whose every step is a local step (`lstep`): at the
pool's code, not locked, writing only the run's bytes, its outcome in the run's frame. `walkC ok` is `walk` that
also checks every step (`ok i d S S' x`: the directive's index, the directive, the state before and after, the
exit) and that the directive is no locked instruction (`unlockedD`); a failed check makes the walk fail, so the
checks are decided with the walk. `walkC_then` turns a walk into `Eventually (lstepP e W fr)`, given what the checks
mean (`hcov`: the after state's writes in `W`; `hfr`: the after state in the frame `fr`), and `ev_lstep` turns that
into a run of `lstep`.

`xhOf`: a host's machine with no external function, so that the walk lemmas stated over `[XHost]` apply under
`[Host]`.
-/

namespace X86.Conc.Rel

open Std X86.Sym

@[expose] public section

/-- A directive that is no locked instruction. -/
def unlockedD : Directive → Bool
  | .instr i => !Conc.instrLocked i
  | _ => true

/-- **The checked walk**: `walk`, every step's directive unlocked and passing `ok`. -/
def walkC (ok : Nat → Directive → SState → SState → Exit → Bool) (code : List Directive) (jt : List (Nat × Nat))
    (cuts : List Nat) : Nat → List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], _ => none
  | fuel + 1, cs, i, d :: ds, S =>
    match stepD d S with
    | none => some [⟨cs, S, .stuck i⟩]
    | some (S', x) =>
      if (unlockedD d && ok i d S S' x) = true then
        match x with
        | .fall => goOn cuts (walkC ok code jt cuts fuel) cs (i + 1) ds S'
        | .jump l => goTo code jt cuts (walkC ok code jt cuts fuel) cs i l S'
        | .cond (.lit true) l => goTo code jt cuts (walkC ok code jt cuts fuel) cs i l S'
        | .cond (.lit false) _ => goOn cuts (walkC ok code jt cuts fuel) cs (i + 1) ds S'
        | .cond c l => do
          let a ← goTo code jt cuts (walkC ok code jt cuts fuel) ((c, true) :: cs) i l S'
          let b ← goOn cuts (walkC ok code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S'
          some (a ++ b)
        | .call l => some [⟨cs, S', .call l (i + 1)⟩]
        | .ret a => some [⟨cs, S', .ret a⟩]
      else none

/-- The checked walk from directive `i`. -/
def runC (ok : Nat → Directive → SState → SState → Exit → Bool) (code : List Directive) (jt : List (Nat × Nat))
    (cuts : List Nat) (i : Nat) (S : SState) (fuel : Nat := 100000) : Option (List Leaf) :=
  walkC ok code jt cuts fuel [] i (code.drop i) S

/-- A directive of a placed function, as an infix of the program. -/
theorem infix_at [Host] {code : List Directive} {k : Nat} (hp : Placed code k) {d : Directive} {j : Nat}
    (h : code.drop j = d :: code.drop (j + 1)) : (d :: code.drop (j + 1)).IsInfixAt Host.prog (k + j) :=
  List.IsInfixAt.trans (show (d :: code.drop (j + 1)).IsInfixAt code j from ⟨[], by rw [List.append_nil, ← h]⟩)
    hp.1 (List.cons_ne_nil _ _)

/-! ## Values of 32-bit operations -/

theorem sub32_one (x : BitVec 64) (h : 1 ≤ x.toNat) (h' : x.toNat < 2 ^ 32) :
    BinOp.apply .sub .W32 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x.toNat - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem cmp32_eq (x y : BitVec 64) :
    CmpOp.apply .eq .W32 x y = decide (x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) := X86.Auto.cmp_eq32 x y

theorem trunc32 (x : BitVec 64) : UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- A host's machine with no external function. -/
@[reducible] def xhOf (h : Host) : XHost where
  toHost := h
  ext := fun _ ↦ none
  ext_trap := fun _ _ h ↦ by cases h

variable [XHost]

/-- **A local step of a segment**: `lstep`'s conditions on one machine state. -/
def lstepP (e : Env) (W : BitVec 64 → Prop) (fr : MachineState → Prop) (s : MachineState)
    (P : MachineState → Prop) : Prop :=
  poolPc e s.pc ∧ lockedAt s.pc = false ∧
    step1 Host.exe s fun s' ↦ SameOutside s.data.dmem s'.data.dmem W ∧ fr s' ∧ P s'

/-- **A segment's run is a run of `lstep`.** -/
theorem ev_lstep {e : Env} {W : BitVec 64 → Prop} {fr goal : MachineState → Prop} {s : MachineState}
    (h : Eventually (lstepP e W fr) goal s) : Eventually (lstep e) Run.at ⟨s, goal, W, fr⟩ := by
  induction h with
  | done s hp => exact .done _ hp
  | step s mid hs _ ih =>
    refine .step _ (fun r ↦ ∃ s', r = ⟨s', goal, W, fr⟩ ∧ mid s')
      ⟨hs.1, hs.2.1, step1_imp hs.2.2 fun s' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, s', rfl, h3⟩⟩ ?_
    rintro r ⟨s', rfl, hm⟩
    exact ih s' hm

theorem lstepP_mono {e : Env} {W : BitVec 64 → Prop} {fr : MachineState → Prop} {s : MachineState}
    {P Q : MachineState → Prop} (h : lstepP e W fr s P) (k : ∀ s', P s' → Q s') : lstepP e W fr s Q :=
  ⟨h.1, h.2.1, step1_imp h.2.2 fun s' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, k s' h3⟩⟩

/-- An unlocked instruction of the program, by its index. -/
theorem lockedAt_of {k : Nat} {ins : Instr} {ds : Program}
    (hdp : ((.instr ins : Directive) :: ds).IsInfixAt Host.prog k)
    (hl : Conc.instrLocked ins = false) : lockedAt (Host.addrOf k) = false := by
  have hk : Host.exe.program[k]? = some { directive := .instr ins, size := Host.layout.size (.instr ins) k } := by
    rw [Host.exe_getElem?, hdp.cons.1]
    rfl
  unfold lockedAt
  rw [instrAt_of_getElem hk (Host.layout.instrSize_pos _)]
  exact hl

/-- **A hand step as a local step**: Kraken's step at an unlocked instruction of the pool's code. -/
theorem lstepP_step1 {e : Env} {W : BitVec 64 → Prop} {fr : MachineState → Prop} {k : Nat} {ins : Instr}
    {ds : Program} (hdp : ((.instr ins : Directive) :: ds).IsInfixAt Host.prog k) (hpool : poolPc e (Host.addrOf k))
    (hl : Conc.instrLocked ins = false) {m : MachineData} {P : MachineState → Prop}
    (h : step1 Host.exe ⟨m, Host.addrOf k⟩ fun st ↦ SameOutside m.dmem st.data.dmem W ∧ fr st ∧ P st) :
    lstepP e W fr ⟨m, Host.addrOf k⟩ P :=
  ⟨hpool, lockedAt_of hdp hl, h⟩

section
variable {e : Env} {W : BitVec 64 → Prop} {fr : MachineState → Prop} {fs0 : UInt64}
  {ok : Nat → Directive → SState → SState → Exit → Bool} {env : Sym.Env} {code : List Directive} {k : Nat}
  {jt : List (Nat × Nat)} {cuts : List Nat}

/-- What `ok` means: the after state's writes in `W`. -/
abbrev CovOk (env : Sym.Env) (W : BitVec 64 → Prop) (ok : Nat → Directive → SState → SState → Exit → Bool) : Prop :=
  ∀ i d S S' x a, ok i d S S' x = true → Written env S' a → W a

/-- What `ok` means: the state after the step at directive `i` (placed at `k`) in the frame. -/
abbrev FrOk (env : Sym.Env) (k : Nat) (fr : MachineState → Prop) (fs0 : UInt64)
    (ok : Nat → Directive → SState → SState → Exit → Bool) : Prop :=
  ∀ i d S S' x st, ok i d S S' x = true → stepD d S = some (S', x) → Match env S' st.data →
    PcOk env x (Host.addrOf (k + i).succ) st → st.data.regs.fsBase = fs0 → fr st

/-- **One checked directive, a local step.** -/
theorem stepD_okC {d : Directive} {ds : Program} {i : Nat} (hdp : (d :: ds).IsInfixAt Host.prog (k + i))
    (hpool : poolPc e (Host.addrOf (k + i))) (hcov : CovOk env W ok) (hfr : FrOk env k fr fs0 ok)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF) (hm : Match env S m)
    (h : stepD d S = some (S', x)) (hok : (unlockedD d && ok i d S S' x) = true)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + i).succ).toBitVec) (hS : ∀ a, Written env S a → W a)
    (hfs : m.regs.fsBase = fs0) :
    Eventually (lstepP e W fr) (fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf (k + i).succ) st ∧
      st.data.regs.fsBase = fs0) ⟨m, Host.addrOf (k + i)⟩ := by
  have hok2 : ok i d S S' x = true := ((Bool.and_eq_true _ _).mp hok).2
  have hS' : ∀ a, Written env S' a → W a := fun a ↦ hcov i d S S' x a hok2
  cases d with
  | label l =>
    simp only [stepD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine .done _ ⟨hm, ?_, hfs⟩
    show Host.addrOf (k + i) = Host.addrOf (k + i + 1)
    rw [Host.addrOf_succ hdp.cons.1]
    show Host.addrOf (k + i) = Host.addrOf (k + i) + Int64.ofNat 0
    simp
  | instr ins =>
    have hl : unlockedD (.instr ins) = true := ((Bool.and_eq_true _ _).mp hok).1
    rcases stepD_one hdp hwf hm h hret with hq | hs
    · exact .done _ ⟨hq.1, hq.2, hfs⟩
    · refine .step _ _ ⟨hpool, ?_, step1_imp (step1_fs _ hs) fun st ⟨⟨hm', hpc'⟩, hfs'⟩ ↦
        ⟨match_sameOutside hwf hm hm' hS hS', hfr i _ S S' x st hok2 h hm' hpc' (hfs'.trans hfs), hm', hpc',
          hfs'.trans hfs⟩⟩ fun _ hq ↦ .done _ hq
      exact lockedAt_of hdp (by simpa only [unlockedD, Bool.not_eq_true'] using hl)
  | byteArray _ => simp [stepD] at h
  | word _ _ => simp [stepD] at h

/-- The checked walk's claim from directive `i`. -/
abbrev ReachesC (e : Env) (W : BitVec 64 → Prop) (fr : MachineState → Prop) (fs0 : UInt64) (env : Sym.Env)
    (k : Nat) (lv : List Leaf) (i : Nat) (m : MachineData) : Prop :=
  Eventually (lstepP e W fr) (fun st ↦ (∃ lf ∈ lv, lf.Holds env k st) ∧ st.data.regs.fsBase = fs0)
    ⟨m, Host.addrOf (k + i)⟩

/-- What a sound continuation of the checked walk gives. -/
abbrev RecOkC (e : Env) (W : BitVec 64 → Prop) (fr : MachineState → Prop) (fs0 : UInt64) (env : Sym.Env)
    (code : List Directive) (k : Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds → (∀ lf ∈ lv, lf.stop.RetOk env k) →
    (∀ a, Written env S a → W a) → CondsOk env cs → ∀ m, Match env S m → m.regs.fsBase = fs0 →
    ReachesC e W fr fs0 env k lv j m

theorem goOn_okC {rec} (hrec : RecOkC e W fr fs0 env code k rec) {cs j ds S lv}
    (h : goOn cuts rec cs j ds S = some lv) (hds : code.drop j = ds) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hS : ∀ a, Written env S a → W a) (hcs : CondsOk env cs) {m : MachineData} (hm : Match env S m)
    (hfs : m.regs.fsBase = fs0) : ReachesC e W fr fs0 env k lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩, hfs⟩
  · exact hrec cs j ds S lv h hds hret hS hcs m hm hfs

theorem goTo_okC (hp : Placed code k) {rec} (hrec : RecOkC e W fr fs0 env code k rec) {cs i l S lv}
    (h : goTo code jt cuts rec cs i l S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hS : ∀ a, Written env S a → W a) (hcs : CondsOk env cs) {st : MachineState} (hm : Match env S st.data)
    (hpc : st.pc = Labels.label l) (hfs : st.data.regs.fsBase = fs0) :
    Eventually (lstepP e W fr) (fun st ↦ (∃ lf ∈ lv, lf.Holds env k st) ∧ st.data.regs.fsBase = fs0) st := by
  unfold goTo at h
  split at h
  · cases h
    exact .done _ ⟨⟨_, List.mem_singleton_self _, hm, hcs, hpc⟩, hfs⟩
  · rename_i j _
    split at h
    · rename_i l' hl
      split at h
      · rename_i hll
        subst hll
        obtain ⟨d, pc⟩ := st
        simp only at hpc
        rw [hp.label hl] at hpc
        subst hpc
        exact goOn_okC hrec h rfl hret hS hcs hm hfs
      · cases h
    · cases h

/-- **The checked walk is sound**: its steps are local steps. -/
theorem walkC_ok (hp : Placed code k) (hwf : env.WF) (hpool : ∀ j < code.length, poolPc e (Host.addrOf (k + j)))
    (hcov : CovOk env W ok) (hfr : FrOk env k fr fs0 ok) :
    ∀ fuel, RecOkC e W fr fs0 env code k (walkC ok code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; simp [walkC] at h
  | succ fuel ih =>
    intro cs i ds S lv h hds hret hS hcs m hm hfs
    cases ds with
    | nil => simp [walkC] at h
    | cons d ds =>
      have hk : (d :: ds).IsInfixAt Host.prog (k + i) :=
        List.IsInfixAt.trans ⟨[], by rw [hds, List.append_nil]⟩ hp.1 (List.cons_ne_nil _ _)
      have hds' : code.drop (i + 1) = ds := List.drop_succ_of hds
      have hi : i < code.length := by
        refine Classical.byContradiction fun hc ↦ ?_
        rw [List.drop_eq_nil_of_le (by omega)] at hds
        cases hds
      simp only [walkC] at h
      split at h
      · cases h
        exact .done _ ⟨⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩, hfs⟩
      · rename_i S' x hd
        split at h
        · rename_i hok
          have hS' : ∀ a, Written env S' a → W a := fun a ↦ hcov i d S S' x a ((Bool.and_eq_true _ _).mp hok).2
          have one := fun hr ↦ stepD_okC (e := e) hk (hpool i hi) hcov hfr hwf hm hd hok hr hS hfs
          split at h
          · refine eventually_trans _ _ _ _ (one nofun) fun st ⟨hm1, hpc, hfs1⟩ ↦ ?_
            obtain ⟨m1, pc⟩ := st
            simp only [PcOk] at hpc
            subst hpc
            exact goOn_okC ih h hds' hret hS' hcs hm1 hfs1
          · exact eventually_trans _ _ _ _ (one nofun) fun st ⟨hm1, hpc, hfs1⟩ ↦
              goTo_okC hp ih h hret hS' hcs hm1 hpc hfs1
          · exact eventually_trans _ _ _ _ (one nofun) fun st ⟨hm1, hpc, hfs1⟩ ↦
              goTo_okC hp ih h hret hS' hcs hm1 (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc) hfs1
          · refine eventually_trans _ _ _ _ (one nofun) fun st ⟨hm1, hpc, hfs1⟩ ↦ ?_
            obtain ⟨m1, pc⟩ := st
            simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
            subst hpc
            exact goOn_okC ih h hds' hret hS' hcs hm1 hfs1
          · rename_i c l _ _
            cases ha : goTo code jt cuts (walkC ok code jt cuts fuel) ((c, true) :: cs) i l S' with
            | none => simp [ha] at h
            | some a =>
              cases hb : goOn cuts (walkC ok code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
              | none => simp [ha, hb] at h
              | some b =>
                simp only [ha, hb] at h
                cases h
                refine eventually_trans _ _ _ _ (one nofun) fun st ⟨hm1, hpc, hfs1⟩ ↦ ?_
                simp only [PcOk] at hpc
                cases hc : c.eval env
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
                  obtain ⟨m1, pc⟩ := st
                  simp only at hpc
                  subst hpc
                  exact eventually_weaken _ _ _ _ (fun _ ⟨⟨lf, hlf, h⟩, hf⟩ ↦
                    ⟨⟨lf, List.mem_append_right _ hlf, h⟩, hf⟩)
                    (goOn_okC ih hb hds' (fun lf h ↦ hret lf (List.mem_append_right _ h)) hS' ⟨hc, hcs⟩ hm1 hfs1)
                · simp only [hc, ↓reduceIte] at hpc
                  exact eventually_weaken _ _ _ _ (fun _ ⟨⟨lf, hlf, h⟩, hf⟩ ↦
                    ⟨⟨lf, List.mem_append_left _ hlf, h⟩, hf⟩)
                    (goTo_okC hp ih ha (fun lf h ↦ hret lf (List.mem_append_left _ h)) hS' ⟨hc, hcs⟩ hm1 hpc
                      hfs1)
          · cases h
            exact eventually_weaken _ _ _ _ (fun st ⟨hm1, hpc, hfs1⟩ ↦
              ⟨⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩, hfs1⟩)
              (one fun _ _ ↦ hret _ (List.mem_singleton_self _))
          · cases h
            exact eventually_weaken _ _ _ _ (fun st ⟨hm1, hpc, hfs1⟩ ↦
              ⟨⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩, hfs1⟩) (one nofun)
        · cases h

/-- **A checked walk run from a machine state**: its steps are local steps; `cont` goes on from each leaf. -/
theorem walkC_then (hp : Placed code k) (hpool : ∀ j < code.length, poolPc e (Host.addrOf (k + j)))
    (hcov : CovOk env W ok) (hfr : FrOk env k fr fs0 ok) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : runC ok code jt cuts i S = some lv) (hwf : env.WF) (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv)
    (hS : ∀ a, Written env S a → W a) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match env S st.data) (hfs : st.data.regs.fsBase = fs0) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → st'.data.regs.fsBase = fs0 →
      Eventually (lstepP e W fr) R st') lv) :
    Eventually (lstepP e W fr) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact eventually_trans _ _ _ _ (walkC_ok hp hwf hpool hcov hfr _ [] i _ S lv hw rfl
    (fun _ h ↦ mem_of_allOf hret h) hS trivial d hm hfs) fun st ⟨⟨lf, hlf, h⟩, hf⟩ ↦ mem_of_allOf cont hlf st h hf

end

end

end X86.Conc.Rel
