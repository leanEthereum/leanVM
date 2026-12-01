module

public import X86.Cfg.SpecW
public import X86.Cfg.SpecWMono
public import X86.Cfg.ConcLiftSStore2
public import X86.Sym.Sound
public import X86.Sym.Facts
public import X86.Spec.CallStep

/-!
# Walks whose every step's writes are confined

`walk_thenW` is `walk_then` for `wstep W`: where every leaf's writes (`Written`) lie in `W`, every step of the walk
writes only in `W`. A directive is at most one machine step (`interp_one`); the state before it and the state after it
agree with the walk's start outside the bytes their symbolic states' writes cover, which the leaves' cover
(`walk_le`), so each step agrees with the one before it outside `W` (`match_sameOutside`). A leaf's `writesWithin`
gives the bound (`written_range`, `written_within`), a leaf without writes none (`written_nil`).

`CallFrame.stepW` is `CallFrame.step` for a confined callee.
-/

namespace X86

open Sym

@[expose] public section

variable [XHostV]

/-- **A directive is at most one step**: its goal at once, or after Kraken's step. -/
theorem interp_one {k : Nat} {d : Directive} {p : Program} (hdp : (d :: p).IsInfixAt Host.prog k)
    {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    post ⟨s, Host.addrOf k⟩ ∨ step1 Host.exe ⟨s, Host.addrOf k⟩ post := by
  have hd : Host.exe.program[k]? = some {directive := d, size := Host.layout.size d k : Kraken.Sized Directive} := by
    rw [Host.exe_getElem?, hdp.cons.1]
    rfl
  rw [Host.addrOf_succ hdp.cons.1] at h
  match hsize: Host.layout.size d k with
  | 0 =>
    left
    simpa [hsize, inert_of_size_zero hsize, Effects.All] using h
  | _+1 =>
    right
    obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hd <| by grind only
    have hmem : ∀ c ∈ pre, c ∈ Host.exe.program := fun c hc =>
      Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
    unfold step1 Executable.step
    change (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) s (Host.addrOf k) _).All post
    rw [hat]
    clear hat
    induction pre with
    | nil => simpa [Directives.interp] using h
    | cons c pre ih =>
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
      obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? m ▸ hm)
      have hz0 : Host.layout.size d' m = 0 := hpre _ List.mem_cons_self
      simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
        inert_of_size_zero hz0]
      exact ih (fun c' hc' => hpre c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- **The instruction at an index** is the one `Conc.instrAt` finds at its address. -/
theorem instrAt_of_getElem {k : Nat} {i : Instr} {n : Nat}
    (hk : Host.exe.program[k]? = some { directive := .instr i, size := n }) (hn : 0 < n) :
    Conc.instrAt (Host.addrOf k) = some (i, n) := by
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hk hn
  unfold Conc.instrAt
  rw [hat, List.findSome?_append, List.findSome?_eq_none_iff.mpr]
  · rfl
  · intro c hc
    have hz := hpre c hc
    have hmem : c ∈ Host.exe.program :=
      Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? j ▸ hj)
    cases d' with
    | instr i' => exact absurd hz (Nat.ne_of_gt (Host.layout.instrSize_pos j))
    | _ => rfl

/-- The bytes an instruction of the program names as stored to, at its address. -/
theorem storesOf_at {k : Nat} {i : Instr} {p : Program} (hdp : (.instr i :: p).IsInfixAt Host.prog k)
    {m : MachineData} {q : BitVec 64} (h : Conc.storesOf ⟨m, Host.addrOf k⟩ q) :
    ∃ r ∈ Conc.instrStores i m.regs m.df ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.size (.instr i) k)⟩,
      InRange r.1 r.2 q := by
  have hk : Host.exe.program[k]? = some { directive := .instr i, size := Host.layout.size (.instr i) k } := by
    rw [Host.exe_getElem?, hdp.cons.1]
    rfl
  unfold Conc.storesOf at h
  rw [instrAt_of_getElem hk (Host.layout.instrSize_pos k)] at h
  exact h

namespace Sym

section
variable {env : Env}

/-- One directive of a block, at most one step, of a directive of positive size (`stepD_ok`). -/
theorem stepD_one' {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF) (hm : Match env S m)
    (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) :
    (Match env S' m ∧ PcOk env x (Host.addrOf k.succ) ⟨m, Host.addrOf k⟩) ∨ (0 < Host.layout.size d k ∧
      step1 Host.exe ⟨m, Host.addrOf k⟩ fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st) := by
  refine step_of_interp (post := fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st) hdp ?_
  cases d with
  | label l =>
    cases h
    exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 => exact stepOp_ok op S S' x m ⟨Host.addrOf k, Host.addrOf k.succ⟩ hwf hm h hret
      | _ => cases h
    | avx aw w op =>
      cases aw with
      | W64 => exact avxOp_ok op S S' x m ⟨Host.addrOf k, Host.addrOf k.succ⟩ hwf hm h
      | _ => cases h
  | byteArray _ => cases h
  | word _ _ => cases h

/-- One directive of a block, at most one step (`stepD_ok`). -/
theorem stepD_one {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF) (hm : Match env S m)
    (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) :
    (Match env S' m ∧ PcOk env x (Host.addrOf k.succ) ⟨m, Host.addrOf k⟩) ∨
      step1 Host.exe ⟨m, Host.addrOf k⟩ fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st :=
  (stepD_one' hdp hwf hm h hret).imp id And.right

/-- Two states a walk passes through agree outside `W` when `W` holds what their writes cover. -/
theorem match_sameOutside {W : BitVec 64 → Prop} {S S' : SState} {m m' : MachineData} (hwf : env.WF)
    (hm : Match env S m) (hm' : Match env S' m') (hS : ∀ a, Written env S a → W a)
    (hS' : ∀ a, Written env S' a → W a) : SameOutside m.dmem m'.dmem W := fun p hp =>
  (hm'.get?_mem0 hwf fun hw => hp (hS' p hw)).trans (hm.get?_mem0 hwf fun hw => hp (hS p hw)).symm

/-- Kraken's step confined to `W`, from a state whose pc satisfies `ok`. -/
def wstepO (ok : Int64 → Prop) (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ok s.pc ∧ wstep W s P

/-- `stepD_okW`, its step from a pc satisfying `ok` where the directive takes one. -/
theorem stepD_okWO {ok : Int64 → Prop} {W : BitVec 64 → Prop} {d : Directive} {p : Program} {k : Nat}
    (hdp : (d :: p).IsInfixAt Host.prog k) (hok : 0 < Host.layout.size d k → ok (Host.addrOf k)) {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WF) (hm : Match env S m) (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) (hS : ∀ a, Written env S a → W a)
    (hS' : ∀ a, Written env S' a → W a) :
    Eventually (wstepO ok W) (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st)
      ⟨m, Host.addrOf k⟩ := by
  cases d with
  | label l =>
    simp only [stepD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine .done _ ⟨hm, ?_⟩
    show Host.addrOf k = Host.addrOf (k + 1)
    rw [Host.addrOf_succ hdp.cons.1]
    show Host.addrOf k = Host.addrOf k + Int64.ofNat 0
    simp
  | instr i =>
    rcases stepD_one' hdp hwf hm h hret with hq | ⟨hpos, hs⟩
    · exact .done _ hq
    · refine .step _ _ ⟨hok hpos, fun q hq ↦ ?_, Conc.step1_imp hs fun st hq =>
        ⟨match_sameOutside hwf hm hq.1 hS hS', hq⟩⟩ fun _ hq => .done _ hq
      obtain ⟨r, hr, hin⟩ := storesOf_at hdp hq
      exact hS' q (stepD_cov hm hwf h _ r hr q hin)
  | byteArray _ => simp [stepD] at h
  | word _ _ => simp [stepD] at h

/-- **One directive, its step confined**: its named stores by `stepD_cov`. -/
theorem stepD_okW {W : BitVec 64 → Prop} {d : Directive} {p : Program} {k : Nat}
    (hdp : (d :: p).IsInfixAt Host.prog k) {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) (hS : ∀ a, Written env S a → W a)
    (hS' : ∀ a, Written env S' a → W a) :
    Eventually (wstep W) (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st)
      ⟨m, Host.addrOf k⟩ :=
  eventually_imp (fun _ _ h => h.2) (stepD_okWO (ok := fun _ => True) hdp (fun _ => trivial) hwf hm h hret hS hS')

/-- Leaves whose writes lie in `W`. -/
abbrev CovL (env : Env) (W : BitVec 64 → Prop) (lv : List Leaf) : Prop := ∀ lf ∈ lv, ∀ a, Written env lf.S a → W a

omit [XHostV] in
theorem cov_of_le {W : BitVec 64 → Prop} {S : SState} {lv : List Leaf}
    (hl : lv ≠ [] ∧ ∀ lf ∈ lv, MemLe S.mem lf.S.mem) (hcov : CovL env W lv) : ∀ a, Written env S a → W a := by
  cases lv with
  | nil => exact absurd rfl hl.1
  | cons lf _ => exact fun a ha => hcov lf List.mem_cons_self a (ha.of_le (hl.2 lf List.mem_cons_self))

omit [XHostV] in
/-- A state without writes covers nothing. -/
theorem written_nil {S : SState} {a : BitVec 64} (h : S.mem = []) : ¬Written env S a := fun ⟨w, hw, _⟩ => by
  rw [h] at hw
  cases hw

omit [XHostV] in
/-- **A leaf's writes by ranges** (`writesWithin`). -/
theorem written_within {S : SState} {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true) {a : BitVec 64}
    (hw : Written env S a) : ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2 := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  obtain ⟨p, hp, hpw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpw
  obtain ⟨⟨hr, hlo⟩, hle⟩ := hpw
  exact ⟨p, hp, b, sz, hr ▸ hb, by omega, by omega⟩

omit [XHostV] in
/-- **A leaf's writes in one region**: where every range of `lim` lies in bytes `[lo, hi)` of region `r`. -/
theorem written_range {S : SState} {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true) {r : Nat}
    {b : BitVec 64} {sz lo hi : Nat} (hb : env.regions[r]? = some (b, sz)) (hnw : NoWrap b hi)
    (hlim : lim.all (fun p => p.1 == r && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) {a : BitVec 64}
    (hw : Written env S a) : InRange (b + BitVec.ofNat 64 lo) (hi - lo) a := by
  unfold NoWrap at hnw
  obtain ⟨p, hp, b', sz', hbq, h1, h2⟩ := written_within h hw
  have hp' := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
  obtain ⟨⟨hr, hlo⟩, hhi⟩ := hp'
  rw [hr, hb, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

variable {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {W : BitVec 64 → Prop}

/-- The confined walk's claim from directive `i`, for the leaves `lv`. -/
abbrev ReachesW (env : Env) (k : Nat) (W : BitVec 64 → Prop) (lv : List Leaf) (i : Nat) (m : MachineData) : Prop :=
  Eventually (wstep W) (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩

/-- What a sound continuation `rec` gives, its leaves' writes in `W`. -/
abbrev RecOkW (env : Env) (code : List Directive) (k : Nat) (W : BitVec 64 → Prop)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds → (∀ lf ∈ lv, lf.stop.RetOk env k) → CovL env W lv →
    CondsOk env cs → ∀ m, Match env S m → ReachesW env k W lv j m

/-- `ReachesW`, each step from a pc satisfying `ok`. -/
abbrev ReachesWO (ok : Int64 → Prop) (env : Env) (k : Nat) (W : BitVec 64 → Prop) (lv : List Leaf) (i : Nat)
    (m : MachineData) : Prop :=
  Eventually (wstepO ok W) (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩

/-- `RecOkW`, each step from a pc satisfying `ok`. -/
abbrev RecOkWO (ok : Int64 → Prop) (env : Env) (code : List Directive) (k : Nat) (W : BitVec 64 → Prop)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds → (∀ lf ∈ lv, lf.stop.RetOk env k) → CovL env W lv →
    CondsOk env cs → ∀ m, Match env S m → ReachesWO ok env k W lv j m

theorem goOn_okW {ok : Int64 → Prop} {rec} (hrec : RecOkWO ok env code k W rec) {cs j ds S lv}
    (h : goOn cuts rec cs j ds S = some lv)
    (hds : code.drop j = ds) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcov : CovL env W lv) (hcs : CondsOk env cs)
    {m : MachineData} (hm : Match env S m) : ReachesWO ok env k W lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩
  · exact hrec cs j ds S lv h hds hret hcov hcs m hm

theorem goTo_okW {ok : Int64 → Prop} (hp : Placed code k) {rec} (hrec : RecOkWO ok env code k W rec) {cs i l S lv}
    (h : goTo code jt cuts rec cs i l S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcov : CovL env W lv)
    (hcs : CondsOk env cs) {st : MachineState} (hm : Match env S st.data) (hpc : st.pc = Labels.label l) :
    Eventually (wstepO ok W) (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
  unfold goTo at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, hpc⟩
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
        exact goOn_okW hrec h rfl hret hcov hcs hm
      · cases h
    · cases h

omit [XHostV] in
theorem covL_left {a b : List Leaf} (h : CovL env W (a ++ b)) : CovL env W a :=
  fun lf hl => h lf (List.mem_append_left _ hl)

omit [XHostV] in
theorem covL_right {a b : List Leaf} (h : CovL env W (a ++ b)) : CovL env W b :=
  fun lf hl => h lf (List.mem_append_right _ hl)

omit [XHostV] in
/-- Weakening a run's goal, for any step relation. -/
theorem Eventually.monoO {σ : Type} {tr : σ → (σ → Prop) → Prop} {p q : σ → Prop} {s : σ} (h : Eventually tr p s)
    (k : ∀ s', p s' → q s') : Eventually tr q s :=
  eventually_weaken _ p q s k h

/-- **The walk is sound, its steps confined** to `W`, which holds every leaf's writes, each from a pc satisfying `ok`
where the directive takes one. -/
theorem walk_okWO {ok : Int64 → Prop} (hp : Placed code k)
    (hok : ∀ i < code.length, ∀ d, Host.prog[k + i]? = some d → 0 < Host.layout.size d (k + i) →
      ok (Host.addrOf (k + i)))
    (hwf : env.WF) : ∀ fuel, RecOkWO ok env code k W (walk code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; simp [walk] at h
  | succ fuel ih =>
    intro cs i ds S lv h hds hret hcov hcs m hm
    have hS := cov_of_le (walk_le code jt cuts (fuel + 1) cs i ds S lv h) hcov
    have hle := walk_le code jt cuts fuel
    cases ds with
    | nil => simp [walk] at h
    | cons d ds =>
      have hk : (d :: ds).IsInfixAt Host.prog (k + i) :=
        List.IsInfixAt.trans ⟨[], by rw [hds, List.append_nil]⟩ hp.1 (List.cons_ne_nil _ _)
      have hds' : code.drop (i + 1) = ds := List.drop_succ_of hds
      have hxi := hok i (by
        have := congrArg List.length hds
        simp only [List.length_drop, List.length_cons] at this
        omega) d hk.cons.1
      simp only [walk] at h
      split at h
      · rename_i S' hd
        refine eventually_trans _ _ _ _
          (stepD_okWO hk hxi hwf hm hd nofun hS (cov_of_le (goOn_le hle h) hcov)) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        exact goOn_okW ih h hds' hret hcov hcs hm1
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okWO hk hxi hwf hm hd nofun hS (cov_of_le (goTo_le hle h) hcov))
          fun st ⟨hm1, hpc⟩ => goTo_okW hp ih h hret hcov hcs hm1 hpc
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okWO hk hxi hwf hm hd nofun hS (cov_of_le (goTo_le hle h) hcov))
          fun st ⟨hm1, hpc⟩ =>
            goTo_okW hp ih h hret hcov hcs hm1 (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc)
      · rename_i S' l hd
        refine eventually_trans _ _ _ _
          (stepD_okWO hk hxi hwf hm hd nofun hS (cov_of_le (goOn_le hle h) hcov)) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
        subst hpc
        exact goOn_okW ih h hds' hret hcov hcs hm1
      · rename_i S' c l hc1 hc2 hd
        cases ha : goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i l S' with
        | none => simp [ha] at h
        | some a =>
          cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            refine eventually_trans _ _ _ _
              (stepD_okWO hk hxi hwf hm hd nofun hS (cov_of_le (goTo_le hle ha) (covL_left hcov)))
              fun st ⟨hm1, hpc⟩ => ?_
            simp only [PcOk] at hpc
            cases hc : c.eval env
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              exact Eventually.monoO (goOn_okW ih hb hds' (fun lf h => hret lf (List.mem_append_right _ h))
                (covL_right hcov) ⟨hc, hcs⟩ hm1) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · simp only [hc, ↓reduceIte] at hpc
              exact Eventually.monoO (goTo_okW hp ih ha (fun lf h => hret lf (List.mem_append_left _ h))
                (covL_left hcov) ⟨hc, hcs⟩ hm1 hpc) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · rename_i S' l hd
        cases h
        exact Eventually.monoO (stepD_okWO hk hxi hwf hm hd (fun _ _ => hret _ (List.mem_singleton_self _)) hS
          (hcov _ (List.mem_singleton_self _)))
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i S' a hd
        cases h
        exact Eventually.monoO (stepD_okWO hk hxi hwf hm hd nofun hS (hcov _ (List.mem_singleton_self _)))
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · cases h
        exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

/-- **The walk is sound, its steps confined** to `W`, which holds every leaf's writes. -/
theorem walk_okW (hp : Placed code k) (hwf : env.WF) : ∀ fuel, RecOkW env code k W (walk code jt cuts fuel) :=
  fun fuel cs j ds S lv h hds hret hcov hcs m hm => eventually_imp (fun _ _ h => h.2)
    (walk_okWO (ok := fun _ => True) hp (fun _ _ _ _ _ => trivial) hwf fuel cs j ds S lv h hds hret hcov hcs m hm)

/-- **A walk run from a machine state, its steps confined** to `W`, which holds each leaf's writes; `cont` goes on
from each leaf (`walk_then`). -/
theorem walk_thenW (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : env.WF) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hcov : AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (wstep W) R st') lv) :
    Eventually (wstep W) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindW (walk_okW hp hwf _ [] i _ S lv (run_eq hw).2 rfl (fun _ h => mem_of_allOf hret h)
    (fun _ h => mem_of_allOf hcov h) trivial d hm) fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- `walk_cases` with its steps confined. -/
theorem walk_casesW (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hcov : CovL env W lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (wstep W) R st') :
    Eventually (wstep W) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindW (walk_okW hp hwf _ [] i _ S lv (run_eq hw).2 rfl hret hcov trivial d hm)
    fun st ⟨lf, hlf, h⟩ => cont lf hlf st h

end

end Sym

/-- **A call step of a confined callee** (`CallFrame.step`): its window inside the caller's `W`. -/
theorem CallFrame.stepW {k i : Nat} {l : Label} {env : Sym.Env} {st : MachineState} {P : MachineData → Prop}
    {Wc : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop} {W : BitVec 64 → Prop}
    {R : MachineState → Prop} {m0 : MachineData} {B : BitVec 64}
    {ws : List (Nat × BitVec 64)} (hcf : CallFrame m0 B ws st.data) (hpc : Sym.Stop.Ok env k st (.call l i))
    (hspec : SpecW (Labels.label l) P Wc Q) (hP : P st.data) (hW : ∀ p, Wc st.data p → W p) {X : BitVec 64 → Prop}
    (hQ : ∀ d', Q st.data d' → SameOutside st.data.dmem d'.dmem X ∧ Saved st.data d')
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      CallFrame m0 B ws st'.data → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (wstep W) R st') : Eventually (wstep W) R st :=
  call_leafW hpc hspec hP hW fun st' hpc' hsp hq => by
    obtain ⟨hf, hsv⟩ := hQ _ hq
    exact cont st' hpc' hsp hq (hcf.call hsv hf hX) hsv.1

end

end X86
