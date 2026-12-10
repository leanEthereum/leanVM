module

public import Elf.Arm.ByteMachine.Sim
public import Elf.Arm.BinaryBridge

/-!
# From matched bytes to a run of the byte machine

If a code memory holds, at the address `lay` gives each function of `spec`, bytes that
`matchArmProgram` accepts for it, then it agrees (`Agrees`) with the `Host` that `mkArmHost` builds
from `spec` and `lay`. So whatever every run of that host reaches, every run of the byte machine
over that code memory reaches (`run_of_loaded`).
-/

namespace NativeRustcArm.ByteMachine

open NativeRustc NativeRustc.Binary.Arm NativeRustc.Binary.Elf64 NativeRustc.ElfWitness
open NativeRustcArm.BinaryBridge

/-! ## The flattened program -/

/-- A directive of a flattened program is a gap filler or a directive of one of the sections. -/
private theorem flat_getElem?_cases (z : ConstExpr) :
    ∀ (secs : List (FlatSec Instr ConstExpr)) (k : Nat) (d : Directive),
      (flattenProg z secs)[k]? = some d →
      (∃ n c, d = .word n c) ∨
        ∃ m, ∃ hm : m < secs.length, ∃ j, k = flatOffsetOf secs m + j ∧ secs[m].prog[j]? = some d
  | [], k, d, h => by simp [flattenProg] at h
  | [s], k, d, h => .inr ⟨0, by simp, k, by simp [flatOffsetOf], by simpa [flattenProg] using h⟩
  | s₁ :: s₂ :: rest, k, d, h => by
    simp only [flattenProg, List.append_assoc] at h
    by_cases hk : k < s₁.prog.length
    · rw [List.getElem?_append_left hk] at h
      exact .inr ⟨0, by simp, k, by simp [flatOffsetOf], by simpa using h⟩
    · rw [List.getElem?_append_right (by omega)] at h
      by_cases hk0 : k - s₁.prog.length = 0
      · rw [hk0] at h
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero,
          Option.some.injEq] at h
        exact .inl ⟨_, _, h.symm⟩
      · obtain ⟨k', hk'⟩ : ∃ k', k - s₁.prog.length = k' + 1 := ⟨k - s₁.prog.length - 1, by omega⟩
        rw [hk'] at h
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at h
        rcases flat_getElem?_cases z (s₂ :: rest) k' d h with hw | ⟨m, hm, j, hkj, hd⟩
        · exact .inl hw
        · refine .inr ⟨m + 1, by simpa using hm, j, ?_, by simpa using hd⟩
          simp only [flatOffsetOf]
          omega

/-- Every section of a checked list ends below `2^64`. -/
private theorem flatSecsOk_bound (l : Layout) :
    ∀ (secs : List (FlatSec Instr ConstExpr)) (k : Nat), flatSecsOk l secs k = true →
      ∀ s ∈ secs, s.vaddr + s.byteLen < 2 ^ 64
  | [], _, _, s, hs => by cases hs
  | [s₀], k, hok, s, hs => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain rfl : s = s₀ := by simpa using hs
    exact hok.2
  | s₁ :: s₂ :: rest, k, hok, s, hs => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have ih := flatSecsOk_bound l (s₂ :: rest) _ hok.2
    rcases List.mem_cons.mp hs with rfl | hs
    · have := ih s₂ List.mem_cons_self
      omega
    · exact ih s hs

/-! ## Bytes and addresses -/

/-- The word `readU32LE` reads from bytes that the code memory holds is the word `fetch` reads. -/
private theorem fetch_of_holds {code : CodeMem} {vaddr : Nat} {bytes : ByteArray}
    (h : Holds code vaddr bytes) {off : Nat} {w : UInt32} (hw : readU32LE bytes off = some w) :
    fetch code (vaddr + off) = some w := by
  unfold readU32LE at hw
  split at hw
  · rename_i hsz
    simp only [Option.some.injEq] at hw
    have h0 := h off (by omega)
    have h1 := h (off + 1) (by omega)
    have h2 := h (off + 2) (by omega)
    have h3 := h (off + 3) (by omega)
    simp only [fetch, bind, Option.bind, pure, h0, ← Nat.add_assoc, ← hw] at h1 h2 h3 ⊢
    simp only [h1, h2, h3]
  · cases hw

private theorem ofNat_add (a b : Nat) : Int64.ofNat a + Int64.ofNat b = Int64.ofNat (a + b) := by
  apply Int64.toBitVec_inj.mp
  change BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b)
  rw [← BitVec.ofNat_add]

private theorem pcAddr_ofNat {a : Nat} (h : a < 2 ^ 64) : pcAddr (Int64.ofNat a) = a := by
  change (BitVec.ofNat 64 a).toNat = a
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- In a host whose instructions are four bytes, directive `j` of a code section placed at
directive `k0` is `codeOffset sec j` bytes after the section's start. -/
private theorem addrOf_code [Host] (h4 : ∀ i, Host.layout.instrSize i = 4) {sec : Program}
    {k0 : Nat} (hinf : sec.IsInfixAt Host.prog k0) (hcode : ∀ d ∈ sec, IsCode d) :
    ∀ j, j ≤ sec.length →
      Host.addrOf (k0 + j) = Host.addrOf k0 + Int64.ofNat (codeOffset sec j) := by
  intro j
  induction j with
  | zero => intro _; simp [codeOffset_zero]
  | succ j ih =>
    intro hj
    have hlt : j < sec.length := by omega
    have hprog : Host.prog[k0 + j]? = some sec[j] := (List.isInfixAt_iff_getElem?.mp hinf) j hlt
    have hsec : sec[j]? = some sec[j] := List.getElem?_eq_getElem hlt
    rw [← Nat.add_assoc, Host.addrOf_succ hprog, ih (by omega)]
    rcases hcode _ (List.getElem_mem hlt) with ⟨l, hl⟩ | ⟨e, he⟩
    · rw [hl] at hsec ⊢
      rw [codeOffset_succ_label hsec]
      simp [Kraken.Layout.size]
    · rw [he] at hsec ⊢
      rw [codeOffset_succ_instr hsec, ← ofNat_add, ← Int64.add_assoc]
      simp [Kraken.Layout.size, h4]

/-- The labels `armProgramLabels` lists for a code section are its `.label` directives, each at
the section's address plus the code before it. -/
private theorem mem_armProgramLabels_go {l : Label} {a : Nat} :
    ∀ (ds : Program) (pc : Nat) (acc : List (Label × Nat)), (∀ d ∈ ds, IsCode d) →
      (l, a) ∈ armProgramLabels.go pc acc ds →
      (l, a) ∈ acc ∨ ∃ j, ds[j]? = some (.label l) ∧ a = pc + codeOffset ds j := by
  intro ds
  induction ds with
  | nil => intro pc acc _ h; exact .inl (by simpa [armProgramLabels.go] using h)
  | cons d ds ih =>
    intro pc acc hcode h
    have hcode' : ∀ d ∈ ds, IsCode d := fun d hd => hcode d (List.mem_cons_of_mem _ hd)
    rcases hcode d List.mem_cons_self with ⟨l', rfl⟩ | ⟨e, rfl⟩
    · rcases ih pc ((l', pc) :: acc) hcode' (by simpa [armProgramLabels.go] using h) with
        hacc | ⟨j, hj, ha⟩
      · rcases List.mem_cons.mp hacc with heq | hacc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact .inr ⟨0, rfl, by simp [codeOffset_zero]⟩
        · exact .inl hacc
      · exact .inr ⟨j + 1, by simpa using hj, by rw [codeOffset_cons_label]; exact ha⟩
    · rcases ih (pc + 4) acc hcode' (by simpa [armProgramLabels.go] using h) with
        hacc | ⟨j, hj, ha⟩
      · exact .inl hacc
      · exact .inr ⟨j + 1, by simpa using hj, by rw [codeOffset_cons_instr]; omega⟩

private theorem mem_armProgramLabels {l : Label} {a : Nat} {va : Nat} {prog : Program}
    (hcode : ∀ d ∈ prog, IsCode d) (h : (l, a) ∈ armProgramLabels va prog) :
    ∃ j, prog[j]? = some (.label l) ∧ a = va + codeOffset prog j := by
  rcases mem_armProgramLabels_go prog va [] hcode h with hacc | h
  · cases hacc
  · exact h

/-! ## The host of a checked layout -/

/-- The functions of `spec` with their addresses in `lay`, as `Loaded` takes them. -/
@[expose] public def placedFns (spec : ArmElfSpec) (lay : ArmElfLayout) : List (Nat × Program) :=
  (spec.codeFns.zip lay.codeAddrs).map fun p => (p.2, p.1.2)

private theorem host_nodup {spec : ArmElfSpec} {lay : ArmElfLayout}
    (hst : lay.structuralOk spec = true) : (progLabels (lay.flatProg spec)).Nodup := by
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true] at hst
  exact nodup_of_labelKeys (allDistinct_sound hst.2)

private theorem host_flatOk {spec : ArmElfSpec} {lay : ArmElfLayout}
    (hst : lay.structuralOk spec = true) :
    flatSecsOk (lay.flatLayout spec) (lay.sortedSections spec) 0 = true := by
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true] at hst
  exact hst.1.2

private theorem host_addrOf (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) (k : Nat) :
    @Host.addrOf (mkArmHost spec lay hst) k =
      ((lay.flatLayout spec).apply (lay.flatProg spec)).addrOf k := by
  unfold Host.addrOf Host.exe
  rw [mkArmHost_prog, mkArmHost_layout]

/-- A function of `spec` is placed in the host at its address in `lay`, and ends below `2^64`. -/
private theorem code_section (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) {fn : String × Program} {va : Nat}
    (hmem : (fn, va) ∈ spec.codeFns.zip lay.codeAddrs) :
    ∃ k0, @Placed (mkArmHost spec lay hst) fn.2 k0 ∧
      @Host.addrOf (mkArmHost spec lay hst) k0 = Int64.ofNat va ∧
      va + countArmInstrs fn.2 * 4 < 2 ^ 64 := by
  have hsec : armCodeFlatSec va fn.2 ∈ lay.sortedSections spec :=
    (mem_sortByVaddr _ _).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨(fn, va), hmem, rfl⟩))
  obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hsec
  have hinf : fn.2.IsInfixAt (lay.flatProg spec) (flatOffsetOf (lay.sortedSections spec) m) := by
    have h := flat_isInfixAt (.int64 0) (lay.sortedSections spec) m hm
    rw [hsec_eq] at h
    exact h
  refine ⟨flatOffsetOf (lay.sortedSections spec) m, ⟨?_, fun j hj => ?_⟩, ?_, ?_⟩
  · rw [mkArmHost_prog]
    exact hinf
  · cases hd : fn.2[j] with
    | label l =>
      obtain ⟨hkj, hget⟩ := List.getElem?_eq_some_iff.mp
        ((List.isInfixAt_iff_getElem?.mp hinf) j hj)
      show (mkArmHost spec lay hst).prog.findIdx? (· = .label l) = _
      rw [mkArmHost_prog]
      exact findIdx?_label_of_nodup _ (host_nodup hst) hkj (hget.trans hd)
    | instr _ => trivial
    | byteArray _ => trivial
    | word _ _ => trivial
  · rw [host_addrOf]
    have := flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) (lay.sortedSections spec) rfl
      (host_flatOk hst) hm
    rw [hsec_eq] at this
    exact this
  · exact flatSecsOk_bound (lay.flatLayout spec) _ 0 (host_flatOk hst) _ hsec

private theorem host_instrSize (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) (i : Nat) :
    (mkArmHost spec lay hst).layout.instrSize i = 4 := by
  rw [mkArmHost_layout]
  rfl

/-- Every entry of the label table of a checked layout is the host's address of its label, when
the functions hold only labels and instructions. -/
private theorem host_label (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true)
    (hcode : ∀ p ∈ spec.codeFns.zip lay.codeAddrs, ∀ d ∈ p.1.2, IsCode d) {l : Label} {a : Nat}
    (h : (l, a) ∈ lay.labelTable spec) :
    @Labels.label (@instLabelsOfHost (mkArmHost spec lay hst)) l = Int64.ofNat a := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨fn, va⟩, hp, hl⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := mem_armProgramLabels (hcode _ hp) hl
    obtain ⟨k0, hpl, haddr, _⟩ := code_section spec lay hst hp
    rw [@Placed.label (mkArmHost spec lay hst) _ _ hpl _ _ hj,
      @addrOf_code (mkArmHost spec lay hst) (host_instrSize spec lay hst) _ _ hpl.1 (hcode _ hp) j
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1), haddr, ofNat_add]
  · obtain ⟨⟨⟨lbl, bs⟩, va⟩, hp, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hp
    have hjr : j < spec.rodataSecs.length := by
      rw [List.length_zip] at hj
      omega
    have hja : j < lay.rodataAddrs.length := by
      rw [List.length_zip] at hj
      omega
    have := (ArmElfLayout.structuralOk_layout spec lay hst).2 j hjr
    rw [List.getElem_zip] at hget
    obtain ⟨h1, h2⟩ := Prod.mk.inj hget
    rw [h1] at this
    rw [this]
    simp [List.getD, hja, h2]

private theorem host_labelsAgree (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true)
    (hcode : ∀ p ∈ spec.codeFns.zip lay.codeAddrs, ∀ d ∈ p.1.2, IsCode d) :
    LabelsAgree (@instLabelsOfHost (mkArmHost spec lay hst)) (tableLookup (lay.labelTable spec)) := by
  intro l a h
  simp only [tableLookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', a'⟩, hfind, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hfind
  have hl : l' = l := by simpa using List.find?_some hfind
  subst hl
  exact host_label spec lay hst hcode hmem

/-- The code memory of a loaded, checked layout agrees with the host of that layout. -/
private theorem agrees (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true)
    (hsym : ∀ fn ∈ spec.codeFns, symbolicTargets fn.2 = true) {code : CodeMem}
    (hload : Loaded code (tableLookup (lay.labelTable spec)) (placedFns spec lay)) :
    @Agrees (mkArmHost spec lay hst) code := by
  have hmatch : ∀ p ∈ spec.codeFns.zip lay.codeAddrs, ∃ bytes, Holds code p.2 bytes ∧
      matchArmProgram bytes p.2 p.1.2 (tableLookup (lay.labelTable spec)) (fun _ => false) false =
        .ok () := fun p hp => hload (p.2, p.1.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hcode : ∀ p ∈ spec.codeFns.zip lay.codeAddrs, ∀ d ∈ p.1.2, IsCode d := fun p hp => by
    obtain ⟨bytes, _, hok⟩ := hmatch p hp
    exact (matchArmProgram_sound hok).2.1
  refine @Agrees.mk (mkArmHost spec lay hst) code
    (fun k i _ => by simpa [Kraken.Layout.size] using host_instrSize spec lay hst k)
    (fun k e hk => ?_)
  rw [mkArmHost_prog] at hk
  rcases flat_getElem?_cases (.int64 0) (lay.sortedSections spec) k _ hk with
    ⟨n, c, hw⟩ | ⟨m, hm, j, rfl, hd⟩
  · cases hw
  · have hraw : (lay.sortedSections spec)[m] ∈ lay.rawSections spec :=
      (mem_sortByVaddr _ _).mp (List.getElem_mem hm)
    rcases List.mem_append.mp hraw with hc | hr
    · obtain ⟨⟨fn, va⟩, hp, heq⟩ := List.mem_map.mp hc
      rw [← heq] at hd
      change fn.2[j]? = some (.instr e) at hd
      obtain ⟨bytes, hholds, hok⟩ := hmatch _ hp
      obtain ⟨w, dec, hw, hdec, hsem⟩ := matchArmProgram_interp
        (host_labelsAgree spec lay hst hcode) (hsym fn (List.of_mem_zip hp).1) hok hd
      have hinf : fn.2.IsInfixAt (mkArmHost spec lay hst).prog
          (flatOffsetOf (lay.sortedSections spec) m) := by
        rw [mkArmHost_prog]
        have h := flat_isInfixAt (.int64 0) (lay.sortedSections spec) m hm
        rw [← heq] at h
        exact h
      have haddr0 : @Host.addrOf (mkArmHost spec lay hst)
          (flatOffsetOf (lay.sortedSections spec) m) = Int64.ofNat va := by
        rw [host_addrOf]
        have := flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) (lay.sortedSections spec) rfl
          (host_flatOk hst) hm
        rw [← heq] at this
        exact this
      have hbound : va + countArmInstrs fn.2 * 4 < 2 ^ 64 := by
        have := flatSecsOk_bound (lay.flatLayout spec) _ 0 (host_flatOk hst) _
          (List.getElem_mem hm)
        rw [← heq] at this
        exact this
      have haddr : @Host.addrOf (mkArmHost spec lay hst)
          (flatOffsetOf (lay.sortedSections spec) m + j) = Int64.ofNat (va + codeOffset fn.2 j) := by
        rw [@addrOf_code (mkArmHost spec lay hst) (host_instrSize spec lay hst) _ _ hinf
          (hcode _ hp) j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1), haddr0, ofNat_add]
      have hle := codeOffset_le (prog := fn.2) j
      rw [haddr, pcAddr_ofNat (by omega)]
      exact ⟨w, dec, fetch_of_holds hholds hw, hdec, hsem⟩
    · obtain ⟨⟨⟨lbl, bs⟩, va⟩, _, heq⟩ := List.mem_map.mp hr
      rw [← heq] at hd
      change ([.label lbl, .byteArray ⟨bs.toArray⟩] : Program)[j]? = some (.instr e) at hd
      rcases j with _ | _ | j <;> simp at hd

/-- **Stage 2.** Let `lay` be a layout that passes the structural checks for `spec`, and let no
PC-relative instruction of a function of `spec` have a literal operand. If the code memory holds,
at the address `lay` gives each function of `spec`, bytes that `matchArmProgram` accepts for it
under the label table of `lay` (with no label left unresolved and no relaxed `ADRP` pair), then
whatever every run from `s` of the `Host` that `mkArmHost` builds from `spec` and `lay` reaches,
every run of the byte machine from `s` over that code memory reaches, with the code unchanged. -/
public theorem run_of_loaded (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true)
    (hsym : ∀ fn ∈ spec.codeFns, symbolicTargets fn.2 = true) {code : CodeMem}
    (hload : Loaded code (tableLookup (lay.labelTable spec)) (placedFns spec lay))
    {post : @Post MachineState} {s : MachineState}
    (h : Eventually (@_root_.step1 (mkArmHost spec lay hst).layout
      (@Host.exe (mkArmHost spec lay hst))) post s) :
    Run (fun b => b.code = code ∧ post b.cpu) ⟨code, s⟩ :=
  @run_of_eventually (mkArmHost spec lay hst) code (agrees spec lay hst hsym hload) post s h

end NativeRustcArm.ByteMachine
