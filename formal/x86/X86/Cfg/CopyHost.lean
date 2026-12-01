module

public import X86.Cfg.CopyOp
public import X86.Cfg.CopyAvx
public import X86.ExtLocal

/-!
# Contracts survive a renaming of the program's labels

A bijection `π` of labels renames a host's program (`Host.relabel π`): same layout, each directive's labels renamed,
GOT slots and thread-local offsets carried along. Sizes and addresses do not change, and each label `π.f l` of the
renamed program is where `l` is in the program (`labelsRel`), so a renamed directive runs as the directive
(`Directive.interp_relabel`): the two hosts step alike (`step1_relabel`, with the same external functions
`stepX_relabel`) and have the same contracts (`Spec.of_relabel`).

So a contract proved for code `F` placed anywhere transfers to a copy `G` with `G.map (relabel π.f) = F`: in the
renamed host `F` sits where `G` does (`Placed.relabel`), every other function placed where it was once renamed, a
label `l` where `π.g l` was (`label_relabel`).
-/

@[expose] public section

open X86

/-- A bijection of labels. -/
structure LabelPerm where
  f : Label → Label
  g : Label → Label
  gf : ∀ l, g (f l) = l
  fg : ∀ l, f (g l) = l

section
variable {σ : Label → Label} {L L' : Labels} (h : LabelsRel σ L L')
include h

theorem Instr.interp_relabel (i : Instr) (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Instr.interp L' (i.relabel σ) s p next jmp = @Instr.interp L i s p next jmp := by
  cases i <;> simp only [Instr.relabel, Instr.interp, Operation.interp_relabel h, AvxOperation.interp_relabel h]

theorem Directive.interp_relabel (d : Directive) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L' (d.relabel σ) s p next jmp = @Directive.interp L d s p next jmp := by
  cases d with
  | instr i => exact Instr.interp_relabel h i s p next jmp
  | word n e => cases n <;> rfl
  | _ => rfl

theorem Directives.interp_relabel (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) :
    @Directives.interp L' (ds.map (Directive.relabelSized σ)) s pc ret = @Directives.interp L ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    simp only [List.map_cons, Directive.relabelSized, Directives.interp, ih, Directive.interp_relabel h]

end

namespace LabelPerm
variable (π : LabelPerm)

theorem f_inj {a b : Label} (hab : π.f a = π.f b) : a = b := by rw [← π.gf a, hab, π.gf]

theorem relabel_eq_label (d : Directive) (l : Label) : d.relabel π.f = .label l ↔ d = .label (π.g l) := by
  cases d with
  | label m =>
    simp only [Directive.relabel, Kraken.Directive.label.injEq]
    exact ⟨fun hm => by rw [← hm, π.gf], fun hm => by rw [hm, π.fg]⟩
  | _ => simp [Directive.relabel]

end LabelPerm

theorem Layout.size_relabel (l : Layout) (σ : Label → Label) (d : Directive) (i : Nat) :
    l.size (d.relabel σ) i = l.size d i := by
  cases d <;> rfl

/-- A program renamed, laid out: the layout's directives renamed. -/
theorem Layout.apply_relabel (l : Layout) (σ : Label → Label) (prog : Program) :
    l.apply (prog.map (Directive.relabel σ)) = ⟨(l.apply prog).startAddr, (l.apply prog).program.map
      (Directive.relabelSized σ)⟩ := by
  simp only [Kraken.Layout.apply, Kraken.Executable.mk.injEq, true_and]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases prog[i]? <;> simp [Directive.relabelSized, Layout.size_relabel]

namespace Kraken.Executable
variable (e : _root_.Executable) (σ : Label → Label)

/-- An executable with its directives renamed. -/
abbrev relabel : _root_.Executable := ⟨e.startAddr, e.program.map (Directive.relabelSized σ)⟩

theorem sizeBefore_relabel (n : Nat) : (e.relabel σ).sizeBefore n = e.sizeBefore n := by
  simp only [sizeBefore, List.map_take, List.map_map]
  rfl

theorem addrOf_relabel (n : Nat) : (e.relabel σ).addrOf n = e.addrOf n := by
  simp only [addrOf, sizeBefore_relabel]

/-- An addressed directive renamed. -/
def relabelAddr (a : Kraken.Addressable _root_.Directive) : Kraken.Addressable _root_.Directive :=
  ⟨Directive.relabelSized σ a.toSized, a.addr⟩

theorem withAddresses_relabel : (e.relabel σ).withAddresses = e.withAddresses.map (relabelAddr σ) := by
  apply List.ext_getElem?
  intro k
  simp only [getElem?_withAddresses_eq, List.getElem?_map, addrOf_relabel, Option.map_map]
  cases e.program[k]? <;> rfl

theorem directivesAtAddress_relabel (a : Int64) :
    (e.relabel σ).directivesAtAddress a = (e.directivesAtAddress a).map (Directive.relabelSized σ) := by
  simp only [directivesAtAddress, withAddresses_relabel, List.dropWhile_map, List.takeWhile_map, List.map_map]
  rfl

end Kraken.Executable

/-- **A host with its program's labels renamed** by `π`: same layout, GOT slots and thread-local offsets carried
along. -/
@[instance_reducible] def Host.relabel (π : LabelPerm) [H : Host] : Host where
  prog := H.prog.map (Directive.relabel π.f)
  layout := H.layout
  gotSlot := fun l => H.gotSlot (π.g l)
  tpoff := fun l => H.tpoff (π.g l)
  addr_determines_offset := fun j k hjk => by
    rw [Layout.apply_relabel] at hjk ⊢
    rw [Kraken.Executable.addrOf_relabel, Kraken.Executable.addrOf_relabel] at hjk
    rw [Kraken.Executable.sizeBefore_relabel, Kraken.Executable.sizeBefore_relabel]
    exact H.addr_determines_offset j k hjk

section
variable [H : Host] (π : LabelPerm)

theorem Host.exe_relabel : (letI := Host.relabel π; Host.exe) = Host.exe.relabel π.f :=
  Layout.apply_relabel _ _ _

/-- The renamed host's labels are the host's through `π`. -/
theorem Host.labelsRel : LabelsRel π.f (Executable.labels Host.exe Host.gotSlot Host.tpoff)
    (letI := Host.relabel π; Executable.labels Host.exe Host.gotSlot Host.tpoff) where
  label l := by
    show ((letI := Host.relabel π; Host.exe).withAddresses.findSome? _).getD _ = _
    rw [Host.exe_relabel, Kraken.Executable.withAddresses_relabel, List.findSome?_map]
    congr 2
    funext x
    simp only [Function.comp_def, Kraken.Executable.relabelAddr, Directive.relabelSized, π.relabel_eq_label, π.gf]
  gotSlot l := congrArg H.gotSlot (π.gf l)
  tpoff l := congrArg H.tpoff (π.gf l)

/-- **The renamed host steps as the host.** -/
theorem step1_relabel : (letI := Host.relabel π; step1 Host.exe) = step1 Host.exe := by
  funext s post
  simp only [step1]
  congr 1
  simp only [Executable.step]
  rw [Host.exe_relabel, Kraken.Executable.directivesAtAddress_relabel]
  exact Directives.interp_relabel (Host.labelsRel π) _ _ _ _

theorem Host.addrOf_relabel (k : Nat) : (letI := Host.relabel π; Host.addrOf k) = Host.addrOf k := by
  show (letI := Host.relabel π; Host.exe).addrOf k = Host.exe.addrOf k
  rw [Host.exe_relabel, Kraken.Executable.addrOf_relabel]

/-- A label of the renamed host is where `π.g` of it is in the host. -/
theorem label_relabel (l : Label) : (letI := Host.relabel π; Labels.label l) = Labels.label (π.g l) := by
  have := (Host.labelsRel π).label (π.g l)
  rw [π.fg] at this
  exact this

end

/-- A host with external functions, renamed: the same external functions, at the same addresses. -/
@[instance_reducible] def XHost0.relabel (π : LabelPerm) [H : XHost0] : XHost0 where
  toHost := Host.relabel π
  ext := H.ext

/-- A host of traps, renamed. -/
@[instance_reducible] def XHost.relabel (π : LabelPerm) [H : XHost] : XHost where
  toXHost0 := XHost0.relabel π
  ext_trap a c hc m post h := H.ext_trap a c hc m post (by
    have e := congrFun (congrFun (step1_relabel π) ⟨m, a⟩) post
    exact cast e h)

theorem isPush_relabel (σ : Label → Label) (d : Directive) : isPush (d.relabel σ) = isPush d := by
  cases d with
  | instr i =>
    cases i with
    | regular a w op => cases op <;> rfl
    | avx => rfl
  | _ => rfl

/-- A view host, renamed by a `π` that keeps `exemptL`. -/
@[instance_reducible] def XHostV.relabel (π : LabelPerm) (hπ : π.f exemptL = exemptL) [H : XHostV] : XHostV where
  toXHost0 := XHost0.relabel π
  ext_ok j d hd hh hpos c hc m post hs := by
    change (H.prog.map (Directive.relabel π.f))[j]? = some d at hd
    rw [List.getElem?_map, Option.map_eq_some_iff] at hd
    obtain ⟨d0, hd0, rfl⟩ := hd
    have hs' : step1 Host.exe ⟨m, Host.addrOf j⟩ post := by
      rw [← Host.addrOf_relabel π j]
      exact cast (congrFun (congrFun (step1_relabel π) _) post) hs
    refine XHostV.ext_ok j d0 hd0 (fun hl ↦ ?_) (by rwa [Layout.size_relabel] at hpos) c
      (by rwa [Host.addrOf_relabel π j] at hc) m post hs'
    rw [← isPush_relabel π.f]
    refine hh ?_
    change (H.prog.map (Directive.relabel π.f))[j - 1]? = _
    rw [List.getElem?_map, hl]
    simp [Directive.relabel, hπ]

section
variable [XHost0] (π : LabelPerm)

/-- **The renamed host steps as the host**, external functions included. -/
theorem stepX_relabel : (letI := XHost0.relabel π; stepX) = stepX := by
  funext s post
  have e := congrFun (congrFun (step1_relabel π) s) post
  show (match XHost0.ext s.pc with
    | some c => extCall c s post | none => (letI := Host.relabel π; step1 Host.exe) s post) = _
  rw [e]
  rfl

theorem Spec.relabel_iff {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} :
    (letI := XHost0.relabel π; Spec e P Q) ↔ Spec e P Q := by
  show (∀ m, P m → Eventually (letI := XHost0.relabel π; stepX) _ _) ↔ _
  rw [stepX_relabel]
  rfl

/-- **A contract in the renamed host holds in the host.** -/
theorem Spec.of_relabel {k : Nat} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : letI := XHost0.relabel π; Spec (Host.addrOf k) P Q) : Spec (Host.addrOf k) P Q := by
  rw [← Host.addrOf_relabel π]
  exact (Spec.relabel_iff π).mp h

/-- A contract at an address of the host holds there in the renamed host. -/
theorem Spec.to_relabel {k : Nat} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Host.addrOf k) P Q) : letI := XHost0.relabel π; Spec (Host.addrOf k) P Q := by
  rw [Host.addrOf_relabel π]
  exact (Spec.relabel_iff π).mpr h

/-- A contract at a label `π.g l` of the host holds at `l` in the renamed host. -/
theorem Spec.to_relabel_label {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Labels.label (π.g l)) P Q) : letI := XHost0.relabel π; Spec (Labels.label l) P Q := by
  rw [label_relabel π]
  exact (Spec.relabel_iff π).mpr h

end

section
variable [H : Host] (π : LabelPerm)

/-- **A copy placed in the host is its original placed in the renamed host.** -/
theorem Placed.relabel {G F : List Directive} {k : Nat} (hp : Placed G k) (hF : G.map (Directive.relabel π.f) = F) :
    letI := Host.relabel π; Placed F k := by
  subst hF
  refine ⟨?_, fun j hj => ?_⟩
  · show (G.map _).IsPrefix ((H.prog.map _).drop k)
    rw [← List.map_drop]
    exact hp.1.map _
  · have hj' : j < G.length := by simpa using hj
    have h2 := hp.2 j hj'
    simp only [List.getElem_map]
    revert h2
    cases G[j] with
    | label m =>
      intro h2
      show (H.prog.map (Directive.relabel π.f)).findIdx? (· = .label (π.f m)) = some (k + j)
      rw [List.findIdx?_map]
      refine Eq.trans ?_ h2
      congr 1
      funext d
      simp only [Function.comp_def, π.relabel_eq_label, π.gf]
    | _ => intro; trivial

end

end
