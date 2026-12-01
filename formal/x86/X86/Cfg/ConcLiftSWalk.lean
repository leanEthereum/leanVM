module

public import X86.Cfg.ConcLiftSStore2
public import X86.Cfg.ConcLiftD
public import X86.Cfg.SpecWKit

/-!
# Walks whose steps name stores only in their write set

`Conc.TaskSpecsS` asks of a task that every step's instruction name as stored to (`Conc.storesOf`) only bytes it may
write: the discipline of the TSO reduction counts a store of a byte's own value as a write. `wstepS W` is `wstep W`
with that, `SpecWS` is `SpecW` over it.

A walk's leaves already bound the steps: the executor records every store an instruction names (`stepD_cov`), and
the writes of every state a walk passes through are among its leaves' (`walk_le`), so a leaf's `writesWithin` that
`walk_thenW` takes gives `walk_thenWS` too (`stepD_okWS`). A label is no step (`stepD_okWS` stays at its address); an
instruction steps at the address `Conc.instrAt` finds it (`instrAt_of_getElem`).
-/

namespace X86

open Sym

@[expose] public section

variable [XHostV]

/-- Kraken's step, its writes in `W`, and every byte its instruction names as stored to in `W`. -/
def wstepS (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  (∀ p, Conc.storesOf s p → W p) ∧ wstep W s P

/-- **A contract whose every step names stores and writes only in `W m`.** -/
def SpecWS (entry : Int64) (P : MachineData → Prop) (W : MachineData → BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (wstepS (W m))
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

theorem wstepS_mono {W W' : BitVec 64 → Prop} (hW : ∀ p, W p → W' p) {s : MachineState} {P : MachineState → Prop}
    (h : wstepS W s P) : wstepS W' s P :=
  ⟨fun p hp ↦ hW p (h.1 p hp), wstep_mono hW h.2⟩

theorem eventually_wstepS_mono {W W' : BitVec 64 → Prop} (hW : ∀ p, W p → W' p) {post : MachineState → Prop}
    {s : MachineState} (h : Eventually (wstepS W) post s) : Eventually (wstepS W') post s :=
  eventually_imp (fun _ _ ↦ wstepS_mono hW) h

theorem eventually_wstep_of_wstepS {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) post s) : Eventually (wstep W) post s :=
  eventually_imp (fun _ _ h ↦ h.2) h

theorem Eventually.bindWS {W : BitVec 64 → Prop} {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) p s) (k : ∀ s', p s' → Eventually (wstepS W) q s') : Eventually (wstepS W) q s :=
  eventually_trans _ p q s h k

theorem Eventually.monoWS {W : BitVec 64 → Prop} {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) p s) (k : ∀ s', p s' → q s') : Eventually (wstepS W) q s :=
  eventually_weaken _ p q s k h

/-- A run naming stores in `W` ends equal to its start outside `W`. -/
theorem wstepS_sameOutside {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) post s) :
    Eventually (wstepS W) (fun st ↦ post st ∧ SameOutside s.data.dmem st.data.dmem W) s := by
  induction h with
  | done s hp => exact .done s ⟨hp, fun _ _ ↦ rfl⟩
  | step s mid hstep _ ih =>
    refine .step s (fun s' ↦ SameOutside s.data.dmem s'.data.dmem W ∧ mid s') ⟨hstep.1, Conc.step1_imp hstep.2
      fun _ h ↦ ⟨h.1, h.1, h.2⟩⟩ ?_
    rintro s' ⟨hw, hm⟩
    refine eventually_trans _ _ _ _ (ih s' hm) fun st ⟨hp, hs⟩ ↦ .done st ⟨hp, fun p hp' ↦ ?_⟩
    rw [hs p hp', hw p hp']

section
variable {entry : Int64} {P : MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
  {Q : MachineData → MachineData → Prop}

theorem SpecWS.specW (h : SpecWS entry P W Q) : SpecW entry P W Q := fun m hm ↦ eventually_wstep_of_wstepS (h m hm)

theorem SpecWS.frame (h : SpecWS entry P W Q) :
    SpecWS entry P W fun m m' ↦ Q m m' ∧ SameOutside m.dmem m'.dmem (W m) :=
  fun m hm ↦ eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, hs⟩ ↦ ⟨h1, h2, h3, hs⟩) (wstepS_sameOutside (h m hm))

theorem SpecWS.mono (h : SpecWS entry P W Q) {P' : MachineData → Prop} {W' : MachineData → BitVec 64 → Prop}
    {Q' : MachineData → MachineData → Prop} (hP : ∀ m, P' m → P m) (hW : ∀ m p, W m p → W' m p)
    (hQ : ∀ m m', P' m → Q m m' → Q' m m') : SpecWS entry P' W' Q' :=
  fun m hm ↦ eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hQ m _ hm h3⟩)
    (eventually_wstepS_mono (hW m) (h m (hP m hm)))

theorem SpecWS.apply (h : SpecWS entry P W Q) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (wstepS (W s.data))
      (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

theorem SpecWS.at_entry {F : List Directive} {k : Nat} {l : Label} (hp : Placed F k) (he : F[0]? = some (.label l))
    (h : SpecWS (Host.addrOf k) P W Q) : SpecWS (Labels.label l) P W Q := by
  rw [hp.label he, Nat.add_zero]
  exact h

end

/-- **A call leaf of a contract naming stores in its window**, which the caller's `W` holds. -/
theorem call_leafWS {env : Sym.Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Wc : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop} {W : BitVec 64 → Prop}
    {R : MachineState → Prop} (hpc : Sym.Stop.Ok env k st (.call l i)) (hspec : SpecWS (Labels.label l) P Wc Q)
    (hP : P st.data) (hW : ∀ p, Wc st.data p → W p)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (wstepS W) R st') :
    Eventually (wstepS W) R st :=
  eventually_trans _ _ _ _ (eventually_wstepS_mono hW (hspec.apply hpc.1 hP))
    fun st' h ↦ cont st' (h.1.trans hpc.2) h.2.1 h.2.2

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

/-- **One instruction naming no store, its step's writes confined**: `eventually_of_interpW` for `wstepS`. -/
theorem eventually_of_interpWS {k : Nat} {i : Instr} {d : Directive} (hd : d = .instr i) {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) (hi : ∀ regs df q, Conc.instrStores i regs df q = [])
    {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post)
    (hW : ∀ st, post st → SameOutside s.dmem st.data.dmem W) : Eventually (wstepS W) post ⟨s, Host.addrOf k⟩ := by
  rcases interp_one hdp h with hq | hs
  · exact .done _ hq
  · refine .step _ _ ⟨fun q hq ↦ ?_, Conc.step1_imp hs fun st hq => ⟨hW st hq, hq⟩⟩ fun _ hq => .done _ hq
    subst hd
    obtain ⟨r, hr, -⟩ := storesOf_at hdp hq
    rw [hi] at hr
    cases hr

namespace Sym

/-- `div_okW` naming no store. -/
theorem div_okWS {env : Env} {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false) {r : Reg64}
    (hdp : (divD w r :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : divState w r S = some S') (hdx : (m.regs.get (.low .rdx w)).toNat = 0)
    (hb : (m.regs.get (.low r w)).toNat ≠ 0) {W : BitVec 64 → Prop} (hS : ∀ a, Written env S a → W a) :
    Eventually (wstepS W) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ := by
  have hS' : ∀ a, Written env S' a → W a := fun a ha => hS a (by unfold Written at ha ⊢; rwa [divState_mem h] at ha)
  refine eventually_of_interpWS rfl hdp (fun _ _ _ ↦ rfl) ?_ fun st hq => match_sameOutside hwf hm hq.1 hS hS'
  simp only [divState, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb', S₁, hS₁, S₂, hS₂, rfl⟩ := h
  have hA := hm.getR ha
  have hB := hm.getR hb'
  rw [hB] at hb
  show (@Operation.interp _ ⟨.W64⟩ w (.div (.reg (.low r w))) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  refine hm.readRM hwf (o := .reg (.low r w)) hb' _ ?_
  have hlt : (m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (m.regs.get (.low .rax w)).isLt
  simp only [hw, Bool.false_eq_true, ↓reduceIte, hdx, Nat.zero_mul, Nat.zero_add]
  have hc : ((low w (b.eval env)).toNat == 0 ||
      decide ((m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat ≥ 2 ^ w.bits)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, Nat.not_le]
    exact ⟨hb, hlt⟩
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro st
  have h₁ : (mkBin .udiv w a b).eval env = ext w (BitVec.ofNat w.bits
      ((m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat)) := by
    rw [eval_mkBin, hA]
    simp only [BinOp.apply]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hA]; exact hlt)]
  have h₂ : (mkBin .umod w a b).eval env = ext w (BitVec.ofNat w.bits
      ((m.regs.get (.low .rax w)).toNat % (low w (b.eval env)).toNat)) := by
    rw [eval_mkBin, hA]
    simp only [BinOp.apply]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (low w (a.eval env)).isLt)]
  have hf : FlagsOk env ⟨none, none, none, none⟩ st :=
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  exact ⟨((hm.setR hS₁ h₁).setR hS₂ h₂).setFlags _ hf, rfl⟩

section
variable {env : Env}

/-- **One directive, its step naming stores and writing in `W`**: `stepD_okW`, the named stores by `stepD_cov`. -/
theorem stepD_okWS {W : BitVec 64 → Prop} {d : Directive} {p : Program} {k : Nat}
    (hdp : (d :: p).IsInfixAt Host.prog k) {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) (hS : ∀ a, Written env S a → W a)
    (hS' : ∀ a, Written env S' a → W a) :
    Eventually (wstepS W) (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st)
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
    rcases stepD_one hdp hwf hm h hret with hq | hs
    · exact .done _ hq
    · refine .step _ _ ⟨fun q hq ↦ ?_, Conc.step1_imp hs fun st hq => ⟨match_sameOutside hwf hm hq.1 hS hS', hq⟩⟩
        fun _ hq => .done _ hq
      obtain ⟨r, hr, hin⟩ := storesOf_at hdp hq
      exact hS' q (stepD_cov hm hwf h _ r hr q hin)
  | byteArray _ => simp [stepD] at h
  | word _ _ => simp [stepD] at h

variable {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {W : BitVec 64 → Prop}

/-- The confined walk's claim from directive `i`, for the leaves `lv`. -/
abbrev ReachesWS (env : Env) (k : Nat) (W : BitVec 64 → Prop) (lv : List Leaf) (i : Nat) (m : MachineData) : Prop :=
  Eventually (wstepS W) (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩

/-- What a sound continuation `rec` gives, its leaves' writes in `W`. -/
abbrev RecOkWS (env : Env) (code : List Directive) (k : Nat) (W : BitVec 64 → Prop)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds → (∀ lf ∈ lv, lf.stop.RetOk env k) → CovL env W lv →
    CondsOk env cs → ∀ m, Match env S m → ReachesWS env k W lv j m

theorem goOn_okWS {rec} (hrec : RecOkWS env code k W rec) {cs j ds S lv} (h : goOn cuts rec cs j ds S = some lv)
    (hds : code.drop j = ds) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcov : CovL env W lv) (hcs : CondsOk env cs)
    {m : MachineData} (hm : Match env S m) : ReachesWS env k W lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩
  · exact hrec cs j ds S lv h hds hret hcov hcs m hm

theorem goTo_okWS (hp : Placed code k) {rec} (hrec : RecOkWS env code k W rec) {cs i l S lv}
    (h : goTo code jt cuts rec cs i l S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcov : CovL env W lv)
    (hcs : CondsOk env cs) {st : MachineState} (hm : Match env S st.data) (hpc : st.pc = Labels.label l) :
    Eventually (wstepS W) (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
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
        exact goOn_okWS hrec h rfl hret hcov hcs hm
      · cases h
    · cases h

/-- **The walk is sound, its steps confined** to `W`, which holds every leaf's writes. -/
theorem walk_okWS (hp : Placed code k) (hwf : env.WF) : ∀ fuel, RecOkWS env code k W (walk code jt cuts fuel) := by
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
      simp only [walk] at h
      split at h
      · rename_i S' hd
        refine eventually_trans _ _ _ _
          (stepD_okWS hk hwf hm hd nofun hS (cov_of_le (goOn_le hle h) hcov)) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        exact goOn_okWS ih h hds' hret hcov hcs hm1
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okWS hk hwf hm hd nofun hS (cov_of_le (goTo_le hle h) hcov))
          fun st ⟨hm1, hpc⟩ => goTo_okWS hp ih h hret hcov hcs hm1 hpc
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okWS hk hwf hm hd nofun hS (cov_of_le (goTo_le hle h) hcov))
          fun st ⟨hm1, hpc⟩ =>
            goTo_okWS hp ih h hret hcov hcs hm1 (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc)
      · rename_i S' l hd
        refine eventually_trans _ _ _ _
          (stepD_okWS hk hwf hm hd nofun hS (cov_of_le (goOn_le hle h) hcov)) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
        subst hpc
        exact goOn_okWS ih h hds' hret hcov hcs hm1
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
              (stepD_okWS hk hwf hm hd nofun hS (cov_of_le (goTo_le hle ha) (covL_left hcov)))
              fun st ⟨hm1, hpc⟩ => ?_
            simp only [PcOk] at hpc
            cases hc : c.eval env
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              exact Eventually.monoWS (goOn_okWS ih hb hds' (fun lf h => hret lf (List.mem_append_right _ h))
                (covL_right hcov) ⟨hc, hcs⟩ hm1) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · simp only [hc, ↓reduceIte] at hpc
              exact Eventually.monoWS (goTo_okWS hp ih ha (fun lf h => hret lf (List.mem_append_left _ h))
                (covL_left hcov) ⟨hc, hcs⟩ hm1 hpc) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · rename_i S' l hd
        cases h
        exact Eventually.monoWS (stepD_okWS hk hwf hm hd (fun _ _ => hret _ (List.mem_singleton_self _)) hS
          (hcov _ (List.mem_singleton_self _)))
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i S' a hd
        cases h
        exact Eventually.monoWS (stepD_okWS hk hwf hm hd nofun hS (hcov _ (List.mem_singleton_self _)))
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · cases h
        exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

/-- **A walk run from a machine state, its steps confined** to `W`, which holds each leaf's writes; `cont` goes on
from each leaf (`walk_then`). -/
theorem walk_thenWS (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : env.WF) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hcov : AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (wstepS W) R st') lv) :
    Eventually (wstepS W) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindWS (walk_okWS hp hwf _ [] i _ S lv (run_eq hw).2 rfl (fun _ h => mem_of_allOf hret h)
    (fun _ h => mem_of_allOf hcov h) trivial d hm) fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- `walk_cases` with its steps confined. -/
theorem walk_casesWS (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hcov : CovL env W lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (wstepS W) R st') :
    Eventually (wstepS W) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindWS (walk_okWS hp hwf _ [] i _ S lv (run_eq hw).2 rfl hret hcov trivial d hm)
    fun st ⟨lf, hlf, h⟩ => cont lf hlf st h

end

end Sym

end

end X86
