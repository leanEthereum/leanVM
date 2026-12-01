module

public import X86.Cfg.SpecWWalk
public import X86.Sym.Div

/-!
# Kit for lifting a pilot to confined steps

`eventually_of_interpW`: one directive's interpretation as a confined step. `div_okW`: `div_ok` confined (a `DIV`
writes no memory). `written_box`: a leaf's writes inside bytes `[lo, hi)` of one region, from a decided
`writesWithin`; `written_cov` for ranges over several regions.
-/

namespace X86

open Sym

@[expose] public section

variable [XHostV]

omit [XHostV] in
/-- An instruction naming no store names none in any set. -/
theorem nil_stores [Labels] {i : Instr} (hi : ∀ regs df q, Conc.instrStores i regs df q = []) {W : BitVec 64 → Prop}
    {regs : Reg64s} {df : Bool} {q : Std.Rco Int64} :
    ∀ r ∈ Conc.instrStores i regs df q, ∀ a, InRange r.1 r.2 a → W a := by
  intro r hr
  rw [hi] at hr
  cases hr

/-- **One instruction, its step confined**: the bytes it names as stored to in `W`, its interpretation's outcomes
each agreeing with the start outside `W`. -/
theorem eventually_of_interpW {k : Nat} {i : Instr} {d : Directive} (hd : d = .instr i) {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineData}
    (hS : ∀ r ∈ Conc.instrStores i s.regs s.df
      ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.size (.instr i) k)⟩, ∀ a, InRange r.1 r.2 a → W a)
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post)
    (hW : ∀ st, post st → SameOutside s.dmem st.data.dmem W) : Eventually (wstep W) post ⟨s, Host.addrOf k⟩ := by
  rcases interp_one hdp h with hq | hs
  · exact .done _ hq
  · refine .step _ _ ⟨fun q hq ↦ ?_, Conc.step1_imp hs fun st hq => ⟨hW st hq, hq⟩⟩ fun _ hq => .done _ hq
    subst hd
    obtain ⟨r, hr, hin⟩ := storesOf_at hdp hq
    exact hS r hr q hin

namespace Sym

omit [XHostV] in
theorem setR_mem {S S' : SState} {w : Width} {r : Reg w} {u : Sym} (h : S.setR r u = some S') : S'.mem = S.mem := by
  unfold SState.setR at h
  split at h
  · split at h <;> (cases h; rfl)
  · cases h

omit [XHostV] in
/-- `DIV` writes no memory. -/
theorem divState_mem {w : Width} {r : Reg64} {S S' : SState} (h : divState w r S = some S') : S'.mem = S.mem := by
  simp only [divState, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, _, b, _, S₁, hS₁, S₂, hS₂, rfl⟩ := h
  exact (setR_mem hS₂).trans (setR_mem hS₁)

/-- **`div_ok`, its step confined**: where `W` holds the state's writes. -/
theorem div_okW {env : Env} {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false) {r : Reg64}
    (hdp : (divD w r :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : divState w r S = some S') (hdx : (m.regs.get (.low .rdx w)).toNat = 0)
    (hb : (m.regs.get (.low r w)).toNat ≠ 0) {W : BitVec 64 → Prop} (hS : ∀ a, Written env S a → W a) :
    Eventually (wstep W) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ := by
  have hS' : ∀ a, Written env S' a → W a := fun a ha => hS a (by unfold Written at ha ⊢; rwa [divState_mem h] at ha)
  refine eventually_of_interpW rfl hdp (nil_stores fun _ _ _ ↦ rfl) ?_
    fun st hq => match_sameOutside hwf hm hq.1 hS hS'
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

omit [XHostV] in
/-- **A leaf's writes, range by range** (`writesWithin`): each range's bytes in `W`. -/
theorem written_cov {env : Env} {S : SState} {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true)
    {W : BitVec 64 → Prop}
    (hl : ∀ p ∈ lim, ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat →
      a.toNat < b.toNat + p.2.2 → W a) : ∀ a, Written env S a → W a := fun a hw => by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := written_within h hw
  exact hl p hp b sz hb a h1 h2

omit [XHostV] in
/-- **A leaf's writes in bytes `[lo, hi)` of region `r`**, which `W` holds. -/
theorem written_box {env : Env} {S : SState} {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true)
    {r : Nat} {b : BitVec 64} {sz lo hi : Nat} (hb : env.regions[r]? = some (b, sz))
    (hlim : lim.all (fun p => p.1 == r && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true)
    {W : BitVec 64 → Prop} (hW : ∀ a : BitVec 64, b.toNat + lo ≤ a.toNat → a.toNat < b.toNat + hi → W a) :
    ∀ a, Written env S a → W a :=
  written_cov h fun p hp b' sz' hb' a h1 h2 => by
    have hp' := List.all_eq_true.mp hlim p hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
    obtain ⟨⟨hr, hlo⟩, hhi⟩ := hp'
    rw [hr, hb, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact hW a (by omega) (by omega)

omit [XHostV] in
/-- A state without writes: its writes in any `W`. -/
theorem written_none {env : Env} {S : SState} (h : S.mem = []) {W : BitVec 64 → Prop} :
    ∀ a, Written env S a → W a := fun _ hw => absurd hw (written_nil h)

/-- Every leaf of a walk's outcome writing only in `lim`'s ranges, decided on the walk itself (its states need not
be exposed). -/
def allWithin (o : Option (List Leaf)) (lim : List (Nat × Nat × Nat)) : Bool :=
  match o with
  | some lv => lv.all fun lf => writesWithin lf.S lim
  | none => false

omit [XHostV] in
theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of_forall fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

omit [XHostV] in
/-- **Every leaf's writes in `W`**, from `allWithin` on the walk, each range's bytes in `W`. -/
theorem allWithin_cov {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv)
    {lim : List (Nat × Nat × Nat)} (h : allWithin o lim = true) {W : BitVec 64 → Prop}
    (hl : ∀ p ∈ lim, ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat →
      a.toNat < b.toNat + p.2.2 → W a) : AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv := by
  subst hw
  exact allOf_of_forall fun lf hlf => written_cov (List.all_eq_true.mp h lf hlf) hl

omit [XHostV] in
/-- **Every leaf's writes in bytes `[lo, hi)` of region `r`**, from `allWithin` on the walk. -/
theorem allWithin_box {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv)
    {lim : List (Nat × Nat × Nat)} (h : allWithin o lim = true) {r : Nat} {b : BitVec 64} {sz lo hi : Nat}
    (hb : env.regions[r]? = some (b, sz))
    (hlim : lim.all (fun p => p.1 == r && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true)
    {W : BitVec 64 → Prop} (hW : ∀ a : BitVec 64, b.toNat + lo ≤ a.toNat → a.toNat < b.toNat + hi → W a) :
    AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv := by
  subst hw
  exact allOf_of_forall fun lf hlf => written_box (List.all_eq_true.mp h lf hlf) hb hlim hW

end Sym

omit [XHostV] in
/-- A byte by its place as a number. -/
theorem inRange_of_nat {x a : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (h1 : x.toNat ≤ a.toNat)
    (h2 : a.toNat < x.toNat + n) : InRange x n a :=
  (inRange_iff hx).2 ⟨h1, h2⟩

end

end X86
