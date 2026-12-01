module

public import X86.Basic
public import X86.Spec.Alloc
public import X86.Sym.FsBase
public import X86.Auto.TransportRen
public import X86.ExtLocal

/-!
# Proof transport across a label renaming

A renaming `ρ : Ren` is a bijection of label names. `renHost ρ` is the host whose program is the
ambient one with every directive renamed (`rD ρ.f`), the same layout and external functions:
its machine is the ambient one (`stepX_ren`), so a contract holds in it exactly when it holds in
the ambient host (`spec_ren`). A function `G` whose code renamed is `F`'s (`G.map (rD ρ.f) = F`,
decided) sits in `renHost ρ` as `F` (`placed_ren`), where `F`'s contract (proved for every host)
applies; its callees' contracts are the ambient ones at the renamed labels (`label_ren`). So
`F`'s theorem gives `G`'s with no walk run again.
-/

namespace X86.Auto.Transport

@[expose] public section

/-! ## Renamings -/

/-- A bijection of label names. -/
structure Ren where
  f : String → String
  g : String → String
  gf : ∀ s, g (f s) = s
  fg : ∀ s, f (g s) = s

/-- `a` and `b` swapped. -/
def swap1 (a b s : String) : String := if s = a then b else if s = b then a else s

theorem swap1_swap1 (a b s : String) : swap1 a b (swap1 a b s) = s := by
  unfold swap1
  by_cases h1 : s = a <;> by_cases h2 : s = b <;> by_cases h3 : a = b <;> simp_all

/-- The swaps of `l`, the last first. -/
def swaps : List (String × String) → String → String
  | [], s => s
  | p :: l, s => swap1 p.1 p.2 (swaps l s)

/-- The swaps of `l`, the first first. -/
def swapsInv : List (String × String) → String → String
  | [], s => s
  | p :: l, s => swapsInv l (swap1 p.1 p.2 s)

theorem swapsInv_swaps : ∀ (l : List (String × String)) (s : String), swapsInv l (swaps l s) = s
  | [], _ => rfl
  | _ :: l, s => by simp only [swaps, swapsInv, swap1_swap1, swapsInv_swaps l s]

theorem swaps_swapsInv : ∀ (l : List (String × String)) (s : String), swaps l (swapsInv l s) = s
  | [], _ => rfl
  | _ :: l, s => by simp only [swaps, swapsInv, swaps_swapsInv l, swap1_swap1]

/-- **The renaming swapping each pair `(a, b)` of `l`**: `b` to `a` when the pairs are disjoint. -/
def Ren.ofSwaps (l : List (String × String)) : Ren := ⟨swaps l, swapsInv l, swapsInv_swaps l, swaps_swapsInv l⟩

theorem Ren.f_inj (ρ : Ren) {a b : String} (h : ρ.f a = ρ.f b) : a = b := by
  rw [← ρ.gf a, h, ρ.gf]

/-! ## Renamed executables -/

section
variable (f : String → String)

/-- An executable with its directives renamed. -/
def rE (e : Executable) : Executable := ⟨e.startAddr, e.program.map (rS f)⟩

/-- An addressed directive renamed. -/
def rAd (a : Kraken.Addressable Directive) : Kraken.Addressable Directive := ⟨rS f a.toSized, a.addr⟩

theorem size_rD (l : Layout) (d : Directive) (i : Nat) : l.size (rD f d) i = l.size d i := by
  cases d <;> rfl

theorem apply_rD (l : Layout) (p : Program) : l.apply (p.map (rD f)) = rE f (l.apply p) := by
  simp only [Kraken.Layout.apply, rE, Kraken.Executable.mk.injEq, true_and]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  cases p[i]? <;> simp [rS, size_rD]

theorem sizeBefore_rE (e : Executable) (n : Nat) : (rE f e).sizeBefore n = e.sizeBefore n := by
  simp only [Kraken.Executable.sizeBefore, rE, ← List.map_take, List.map_map]
  rfl

theorem addrOf_rE (e : Executable) (n : Nat) : (rE f e).addrOf n = e.addrOf n := by
  simp only [Kraken.Executable.addrOf, sizeBefore_rE]
  rfl

theorem withAddresses_rE (e : Executable) : (rE f e).withAddresses = e.withAddresses.map (rAd f) := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq, Kraken.Executable.getElem?_withAddresses_eq,
    addrOf_rE]
  simp only [rE, List.getElem?_map, Option.map_map]
  cases e.program[k]? <;> rfl

theorem directivesAt_rE (e : Executable) (a : Int64) :
    (rE f e).directivesAtAddress a = (e.directivesAtAddress a).map (rS f) := by
  simp only [Kraken.Executable.directivesAtAddress, withAddresses_rE, List.dropWhile_map, List.takeWhile_map,
    List.map_map]
  rfl

theorem rD_eq_label (ρ : Ren) (d : Directive) (l : Label) : rD ρ.f d = .label (ρ.f l) ↔ d = .label l := by
  cases d with
  | label x => exact ⟨fun h => by rw [ρ.f_inj (Kraken.Directive.label.inj h)], fun h => by rw [h]; rfl⟩
  | _ => simp [rD]

theorem findSome?_map' {α β γ : Type} (g : α → β) (p : β → Option γ) :
    ∀ l : List α, (l.map g).findSome? p = l.findSome? (fun x => p (g x))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.findSome?_cons, findSome?_map' g p l]

/-- The renamed executable's labels at `ρ.f l` are the executable's at `l`. -/
theorem labRel_rE (ρ : Ren) (e : Executable) (slots tp : Label → Int64) :
    LabRel ρ.f (Executable.labels e slots tp)
      (Executable.labels (rE ρ.f e) (fun l => slots (ρ.g l)) (fun l => tp (ρ.g l))) where
  label l := by
    show ((rE ρ.f e).withAddresses.findSome? _).getD (-1) = (e.withAddresses.findSome? _).getD (-1)
    rw [withAddresses_rE, findSome?_map']
    congr 2
    funext x
    obtain ⟨⟨d, sz⟩, ad⟩ := x
    simp only [rAd, rS, rD_eq_label]
  got l := show slots (ρ.g (ρ.f l)) = slots l by rw [ρ.gf]
  tp l := show tp (ρ.g (ρ.f l)) = tp l by rw [ρ.gf]

theorem step1_rE {lay : Layout} {L L' : Labels} (h : LabRel f L L') (e : Executable) (s : MachineState)
    (post : MachineState → Prop) : @step1 lay L' (rE f e) s post = @step1 lay L e s post := by
  simp only [step1, Executable.step, directivesAt_rE, rDs_interp h]

end

/-! ## The renamed host -/

section
variable [XHost0]

/-- The ambient host with its program renamed by `ρ`. -/
@[instance_reducible] def renH (ρ : Ren) : Host where
  prog := Host.prog.map (rD ρ.f)
  layout := Host.layout
  gotSlot l := Host.gotSlot (ρ.g l)
  tpoff l := Host.tpoff (ρ.g l)
  addr_determines_offset j k hjk := by
    rw [apply_rD, addrOf_rE, addrOf_rE] at hjk
    rw [apply_rD, sizeBefore_rE, sizeBefore_rE]
    exact Host.addr_determines_offset j k hjk

theorem exe_renH (ρ : Ren) : (letI := renH ρ; Host.exe) = rE ρ.f Host.exe :=
  apply_rD ρ.f Host.layout Host.prog

theorem step1_renH (ρ : Ren) (s : MachineState) (post : MachineState → Prop) :
    (letI := renH ρ; step1 Host.exe s post) = step1 Host.exe s post := by
  show @step1 Host.layout (Executable.labels (Host.layout.apply (Host.prog.map (rD ρ.f)))
    (fun l => Host.gotSlot (ρ.g l)) (fun l => Host.tpoff (ρ.g l)))
    (Host.layout.apply (Host.prog.map (rD ρ.f))) s post = _
  rw [apply_rD]
  exact step1_rE ρ.f (labRel_rE ρ _ _ _) _ s post

/-- **The renamed host**: the ambient one's program renamed by `ρ`, its external functions. -/
@[instance_reducible] def renHost (ρ : Ren) : XHost0 where
  toHost := renH ρ
  ext := XHost0.ext

/-- **Its machine is the ambient one.** -/
theorem stepX_ren (ρ : Ren) : @stepX (renHost ρ) = @stepX _ := by
  funext s post
  show (match XHost0.ext s.pc with
    | some c => extCall c s post
    | none => (letI := renH ρ; step1 Host.exe s post)) =
    (match XHost0.ext s.pc with
    | some c => extCall c s post
    | none => step1 Host.exe s post)
  cases XHost0.ext s.pc with
  | some c => rfl
  | none => exact step1_renH ρ s post

/-- **A contract holds in the renamed host exactly when it holds.** -/
theorem spec_ren (ρ : Ren) {a : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} :
    (letI := renHost ρ; Spec a P Q) ↔ Spec a P Q := by
  show (∀ m, P m → Eventually (@stepX (renHost ρ)) _ _) ↔ _
  rw [stepX_ren]
  rfl

theorem addrOf_ren (ρ : Ren) (k : Nat) : (letI := renHost ρ; Host.addrOf k) = Host.addrOf k := by
  show (letI := renH ρ; Host.exe).addrOf k = _
  rw [exe_renH, addrOf_rE]
  rfl

/-- **The renamed host's labels**: `x` is where `ρ.g x` is. -/
theorem label_ren (ρ : Ren) (x : String) : (letI := renHost ρ; Labels.label x) = Labels.label (ρ.g x) := by
  show @Labels.label (Executable.labels (letI := renH ρ; Host.exe) (fun l => Host.gotSlot (ρ.g l))
    (fun l => Host.tpoff (ρ.g l))) x = _
  rw [exe_renH, ← ρ.fg x, (labRel_rE ρ Host.exe Host.gotSlot Host.tpoff).label, ρ.gf]

theorem findIdx?_rD (ρ : Ren) (l : Label) :
    (Host.prog.map (rD ρ.f)).findIdx? (· = .label (ρ.f l)) = Host.prog.findIdx? (· = .label l) := by
  rw [List.findIdx?_map]
  congr 1
  funext d
  simp only [Function.comp_def, rD_eq_label]

/-- **Code placed at `k` is placed there renamed in the renamed host.** -/
theorem placed_ren (ρ : Ren) {G : List Directive} {k : Nat} (hp : Placed G k) :
    (letI := renHost ρ; Placed (G.map (rD ρ.f)) k) := by
  refine ⟨?_, fun j hj => ?_⟩
  · show (G.map (rD ρ.f)).IsPrefix ((Host.prog.map (rD ρ.f)).drop k)
    rw [← List.map_drop]
    exact hp.1.map _
  · have hj' : j < G.length := by simpa using hj
    have := hp.2 j hj'
    rw [List.getElem_map]
    revert this
    cases G[j] with
    | label l => exact fun h => (findIdx?_rD ρ l).trans h
    | _ => exact fun _ => trivial

/-- **Transport**: `G`'s code renamed is `F`'s, so `F`'s contract at `k`, in the renamed host, is `G`'s. -/
theorem spec_transport (ρ : Ren) {F G : List Directive} (hFG : G.map (rD ρ.f) = F) {k : Nat} (hp : Placed G k)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hF : (letI := renHost ρ; Placed F k) → (letI := renHost ρ; Spec (Host.addrOf k) P Q)) :
    Spec (Host.addrOf k) P Q := by
  have h := hF (hFG ▸ placed_ren ρ hp)
  rwa [spec_ren, addrOf_ren] at h

/-- A callee's contract in the renamed host, from the ambient one at the label `ρ` gives it. -/
theorem callee_ren (ρ : Ren) {x : String} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Labels.label (ρ.g x)) P Q) : (letI := renHost ρ; Spec (Labels.label x) P Q) := by
  rw [spec_ren, label_ren]
  exact h

/-- The external functions keep the FS base in the renamed host: they are the ambient ones. -/
theorem extFs_ren (ρ : Ren) (h : X86.Sym.ExtFs) : (letI := renHost ρ; X86.Sym.ExtFs) := h

/-- libc's contracts in the renamed host, when `ρ` keeps libc's names. -/
theorem libc_ren [AllocModel] (ρ : Ren) (hm : ρ.g "malloc" = "malloc") (hc : ρ.g "calloc" = "calloc")
    (hp : ρ.g "posix_memalign" = "posix_memalign") (hr : ρ.g "realloc" = "realloc") (hf : ρ.g "free" = "free")
    (h : Alloc.Libc) : (letI := renHost ρ; Alloc.Libc) :=
  @Alloc.Libc.mk _ (renHost ρ) (by rw [label_ren, hm]; exact h.mallocC) (by rw [label_ren, hc]; exact h.callocC)
    (by rw [label_ren, hp]; exact h.posixMemalignC) (by rw [label_ren, hr]; exact h.reallocC)
    (by rw [label_ren, hf]; exact h.freeC) h.freeOk h.fsKept

end

theorem isPush_rD (f : String → String) (d : Directive) : isPush (rD f d) = isPush d := by
  cases d with
  | instr i =>
    cases i with
    | regular a w op => cases op <;> rfl
    | avx => rfl
  | _ => rfl

section
variable [XHostV]

/-- **The renamed view host**: `ρ` keeps `exemptL`. -/
@[instance_reducible] def renHostV (ρ : Ren) (hρ : ρ.f exemptL = exemptL) : XHostV where
  toXHost0 := renHost ρ
  ext_ok j d hd hh hpos c hc m post hs := by
    change (Host.prog.map (rD ρ.f))[j]? = some d at hd
    rw [List.getElem?_map, Option.map_eq_some_iff] at hd
    obtain ⟨d0, hd0, rfl⟩ := hd
    have hs' : step1 Host.exe ⟨m, Host.addrOf j⟩ post := by
      rw [← addrOf_ren ρ j]
      exact (step1_renH ρ _ post).mp hs
    refine XHostV.ext_ok j d0 hd0 (fun hl ↦ ?_) (by rwa [size_rD] at hpos) c (by rwa [addrOf_ren ρ j] at hc) m post
      hs'
    rw [← isPush_rD ρ.f]
    refine hh ?_
    change (Host.prog.map (rD ρ.f))[j - 1]? = _
    rw [List.getElem?_map, hl]
    simp [rD, hρ]

end

end

end X86.Auto.Transport
