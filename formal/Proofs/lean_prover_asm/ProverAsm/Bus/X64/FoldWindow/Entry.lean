module

public import ProverAsm.Bus.X64.FoldWindow.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.FoldWindow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldScalarClosure2

/-!
# `fold_scalar`'s window: the entry

The entry cut from `FoldWindowPre` (`entry_at`: the frame, the environment, `memcpy`'s GOT slot and
the constants), and its walk to the environment's first load (`entry_step`, to `c0`: the runs'
`Vec`, the fold's environment and the callees' return slot new).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 440 labs

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {inputs : BitVec 64 → Prop} {m0 : MachineData}

theorem g0_low {j : Nat} (hj : j < 18) : g0 m0 j = fixedG m0 440 j := entryG_low hj

theorem g0_lab {j : Nat} (hj : j < 5) : g0 m0 (18 + j) = (Kraken.label! labs[j]!.1).toBitVec := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by simp [labs, gotLabs, cLabs]; omega⟩]
  simp only [show 18 + j - 18 = j by omega]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]
  rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 440, 448), (reg m0 .rdi, 16), (gotAddr "memcpy", 8),
        (lab ".LCPI398_0", 32), (lab ".LCPI398_1", 32), (lab ".LCPI398_2", 32), (lab ".LCPI398_3", 32)] := by
  show [(g0 m0 17, 448), (g0 m0 5, 16), (g0 m0 18, 8), (g0 m0 19, 32), (g0 m0 20, 32), (g0 m0 21, 32),
    (g0 m0 22, 32)] = _
  rw [g0_low (by decide), g0_low (by decide), g0_lab (j := 0) (by decide), g0_lab (j := 1) (by decide),
    g0_lab (j := 2) (by decide), g0_lab (j := 3) (by decide), g0_lab (j := 4) (by decide)]
  rfl

/-- The entry's regions' kinds. -/
def entryKs : List Kd := [.frm, .obj, .lab, .lab, .lab, .lab, .lab]

theorem entry_frame_lt (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 440).toNat = (rspOf m0).toNat - 440 := rsp_sub hI (by omega)

/-- The entry's regions, their kinds. -/
theorem entry_inK (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) :
    ∀ j b len, (entry.envAt k (g0 m0) m0).regions[j]? = some (b, len) →
      InK S n m0 identity values (entryKs.getD j .frm) b len ∧ 0 < len := by
  intro j b len h
  rw [entry_regions] at h
  have hs := entry_frame_lt hI hS
  have := stack_facts hI
  have hl : ∀ x ∈ labRegs, InK S n m0 identity values .lab x.1 x.2 := fun x hx => ⟨x, hx, le_rfl, le_rfl⟩
  match j, h with
  | 0, h => cases h; exact ⟨⟨by rw [hs], by rw [hs]; omega⟩, by decide⟩
  | 1, h => cases h; exact ⟨⟨(reg m0 .rdi, 16), by simp [objs], le_rfl, le_rfl⟩, by decide⟩
  | 2, h => cases h; exact ⟨hl (gotAddr "memcpy", 8) (by simp [labRegs]), by decide⟩
  | 3, h => cases h; exact ⟨hl (lab ".LCPI398_0", 32) (by simp [labRegs]), by decide⟩
  | 4, h => cases h; exact ⟨hl (lab ".LCPI398_1", 32) (by simp [labRegs]), by decide⟩
  | 5, h => cases h; exact ⟨hl (lab ".LCPI398_2", 32) (by simp [labRegs]), by decide⟩
  | 6, h => cases h; exact ⟨hl (lab ".LCPI398_3", 32) (by simp [labRegs]), by decide⟩

/-- The constants' words. -/
def litOf : Sym → Nat
  | .lit v => v
  | _ => 0

omit [Host] in
theorem cW_bytes : ∀ w ∈ labW.drop 1, w.n = 8 ∧ 3 ≤ w.r ∧ w.r < 7 ∧ w.v = .lit (litOf w.v) ∧
    ∀ i < 8, ((cTabs.getD (w.r - 3) default).2)[w.off + i]? = some (Sym.byteOf (BitVec.ofNat 64 (litOf w.v)) i) := by
  decide +kernel

omit [Host] in
theorem labs_cTabs : ∀ j < 4, labs[j + 1]!.1 = (cTabs.getD j default).1 := by decide

/-- **At the entry.** -/
theorem entry_at (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) :
    At2 k m0 440 (Out S n m0) NoH entry (fun _ d => d.df = false ∧ Mem S n m0 d) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hS' : 440 ≤ S := by omega
  have hk : ∀ w ∈ labW ++ selfW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
    intro w hw i hi
    rcases List.mem_append.mp hw with hw | hw
    swap
    · -- the environment's words, their loads
      have b1 : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rdi :=
        Env.base_eq (env := entry.envAt k (g0 m0) m0) (n := 16) (by rw [entry_regions]; rfl)
      have hE : (reg m0 .rdi, 16) ∈ objs m0 identity values := by simp [objs]
      obtain ⟨-, hmE, -⟩ := hI.obj _ hE
      have hsw : ∀ o, o + 8 ≤ 16 → i < 8 → m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 (o + i)) =
          some (Sym.byteOf ((entry.envAt k (g0 m0) m0).load 1 o 8) i) := fun o ho hi => by
        have hm8 : Mapped (entry.envAt k (g0 m0) m0).mem0 ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 o) 8 := by
          rw [b1]; intro t ht; rw [addr_add]; exact hmE _ (by omega)
        rw [load_word hm8, ← addr_add]
        exact get?_of_word hm8 hi
      simp only [selfW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hsw 0 (by decide) hi
      · exact hsw 8 (by decide) hi
    have hw' : w ∈ labW.take 1 ++ labW.drop 1 := by rw [List.take_append_drop]; exact hw
    rcases List.mem_append.mp hw' with h | h
    · have hgot : ∀ l ∈ ["memcpy"], ∀ i < 8, m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
          some (Sym.byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl i hi => GotAt.byte hI.got
            (by simp at hl; simp [hl]) hi
      have hw1 : w = ⟨2, 0, 8, .label "memcpy"⟩ := by simpa [labW, gotWords] using h
      subst hw1
      have hb := g0_lab (m0 := m0) (j := 0) (by decide)
      show m0.dmem.get? (g0 m0 18 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb, Nat.zero_add]
      exact hgot "memcpy" (by simp) i hi
    · obtain ⟨hn, hr3, hr7, hv, hby⟩ := cW_bytes w h
      rw [hn] at hi
      obtain ⟨j, hj, hjr⟩ : ∃ j < 4, w.r = 3 + j := ⟨w.r - 3, by omega, by omega⟩
      have hbase : (entry.envAt k (g0 m0) m0).base w.r = lab (cTabs.getD j default).1 := by
        have := entry_label_base (fsz := 440) (rest := [(Reg64.rdi.idx, 16)]) (labs := labs) (lw := labW)
          (ret := 0) (ro := [1, 2, 3, 4, 5, 6]) (bd := []) (m0 := m0) (k := k) (j := j + 1) (by simp [labs, gotLabs, cLabs]; omega)
        rw [hjr, show 3 + j = 1 + [(Reg64.rdi.idx, 16)].length + (j + 1) by simp; omega]
        refine this.trans ?_
        rw [← labs_cTabs j hj, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [labs, gotLabs, cLabs]; omega)]
        rfl
      have ht : cTabs.getD j default ∈ cTabs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cTabs]; omega)]; exact List.getElem_mem _
      obtain ⟨⟨hbytes, -⟩, -⟩ := table_at hI ht
      have hb := hby i hi
      rw [show w.r - 3 = j by omega] at hb
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hb
      rw [hbase, hbytes _ hlt, heq, hv]
      rfl
  have hlen : ∀ j b len, (entry.envAt k (g0 m0) m0).regions[j]? = some (b, len) → j < 7 := fun j b len h => by
    rw [entry_regions] at h
    by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  refine At2.entry2 (wf_by hI hS' rfl (Kept.refl _) entryKs (entry_inK hI hS) ?_) hk ?_ ⟨hI.df, fun _ _ => rfl⟩
  · intro j j2 b b2 len len2 h h2 hro hne
    have hj := hlen j b len h
    have hj2 := hlen j2 b2 len2 h2
    have hro' : j ∉ [1, 2, 3, 4, 5, 6] := hro
    have h0 : j = 0 := by simp at hro'; omega
    subst h0
    match j2, hj2 with
    | 0, _ => exact absurd rfl hne
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  · intro j b len h i hi ho
    have h' : (entry.envAt k (g0 m0) m0).regions[j]? = some (b, len) := h
    obtain ⟨hin, -⟩ := entry_inK (k := k) hI hS j b len h'
    have hj := hlen j b len h'
    have hnw := (inK_facts hI hS' hin).1
    have hb := toNat_add_ofNat b i (by unfold NoWrap at hnw; omega)
    have hkb := kb_of hin (a := b + BitVec.ofNat 64 i) (by omega) (by omega)
    rw [kb_out hI hS' hkb] at ho
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact absurd ho (by decide)

/-- The edge to `c0`: the runs' `Vec`, the fold's environment, the callees' return slot. -/
def σC : List (Nat × Sym) := [(23, envC), (24, envF), (27, .ptr 0 (-8))]

omit [Host] in
/-- The kinds of `c0`'s regions are `rs0`'s. -/
theorem c0_kinds : kindsOk c0 ks0 7 = true := by decide +kernel

/-- **From the entry to the environment's first load.** -/
theorem entry_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 440 (Out S n m0) NoH c0 (fun g d => Bs S n m0 g d ∧ True) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hI hS
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have hreg := entry_regions (k := k) (m0 := m0) (d := m0)
  have b1 : env.base 1 = reg m0 .rdi := Env.base_eq (env := env) (n := 16) (by rw [hreg]; rfl)
  have hE : (reg m0 .rdi, 16) ∈ objs m0 identity values := by simp [objs]
  obtain ⟨-, hmE, -⟩ := hI.obj _ hE
  have w : ∀ j, j + 8 ≤ 16 → (Sym.load 1 j 8).eval env = word m0.dmem (off (reg m0 .rdi) j) := fun j hj => by
    show env.load 1 j 8 = _
    rw [load_word (by rw [b1]; intro i hi; rw [addr_add]; exact hmE _ (by omega)), b1]
    rfl
  have g17 : gOf σC env 17 = rspOf m0 - BitVec.ofNat 64 440 := by
    rw [gOf_keep (by decide)]; exact hA.fixed.base_eq
  have glow : ∀ j < 23, gOf σC env j = g0 m0 j := fun j hj => by
    rw [gOf_keep (by simp [σC]; omega)]; rfl
  have hfix : Fixed m0 440 (gOf σC env) := hA.fixed.of_low fun j hj => glow j (by omega)
  have hlb : ∀ j < 5, gOf σC env (18 + j) = lab (labs.getD j default).1 := fun j hj => by
    rw [glow _ (by omega), g0_lab hj, List.getElem!_eq_getElem?_getD]
    rfl
  have h23 : gOf σC env 23 = cA m0 := by
    rw [gOf_lookup (T := envC) rfl, envC, w 0 (by decide), off, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]; rfl
  have h24 : gOf σC env 24 = fA m0 := by
    rw [gOf_lookup (T := envF) rfl, envF, w 8 (by decide)]; rfl
  have h27 : gOf σC env 27 = g0 m0 17 - BitVec.ofNat 64 8 := by
    rw [gOf_lookup (T := .ptr 0 (-8)) rfl]
    show env.base 0 + BitVec.ofInt 64 (-8) = _
    rw [Env.base_eq (env := env) (n := 448) (by rw [hreg]; rfl), hA.fixed.base_eq,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg]
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hA0 : entry.rs[0]? = some (17, 448) := rfl
  have hB0 : c0.rs[0]? = some (17, 448) := rfl
  have hBd : c0.dirty = [(0, 0, 440)] := rfl
  have hok : edgeOk2 σC entry c0 7 wE.S0 [(0, 0, 440)] = true := by decide +kernel
  refine .done _ ⟨_, fstep0 hI hS hA id hA0 hB0 (fun q hq => by cases hq) hBd hm hpc (σ := σC) (p := 7)
    (lim := [(0, 0, 440)]) hok hlb h23 h24 h27 (fun a h => .inl h)
    (fresh_by hI (by omega) hk ks0 c0_kinds fun j b len h => ?_) (fun _ => al0_ok rfl (by rw [h27, g17]; rfl)) (fun q hq => by cases hq) trivial⟩
  have hj : j < rs0.length := by
    rw [Cut.regions_get] at h
    by_contra hc; rw [List.getElem?_eq_none (by simp [c0]; omega)] at h; cases h
  exact rs0_inK (k := k) (d := st'.data) hI hS (c := c0) rfl hfix hlb h23 h24 (by rw [h27, g17]; rfl) j hj b len h

end

end

end ProverAsm.Bus.X64.FoldWindow
