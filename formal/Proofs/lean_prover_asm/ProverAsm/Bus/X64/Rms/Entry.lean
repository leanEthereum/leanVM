module

public import ProverAsm.Bus.X64.Rms.Step
public import ProverAsm.Bus.X64.Rms.Setup

/-!
# `round_message_scalar`'s window: the entry

The entry cut from `RmsPre` (`entry_at`: the frame, the message, the environment, the nibbles), and
its walk to the window width's and the full pairs' words (`entry_step`, to `s11`).

`Base`: what the cuts' four first regions are (`baseRs`: the frame, the message, the environment,
the nibbles), from `Fixed` and the label region; `base_wf` their well-formedness.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (lab load_word gOf_lookup gOf_keep)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 728 elabs

/-- `s11`'s facts: the window width's and the full pairs' words. -/
def Q11 (m0 : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop := g 22 = aA m0 ∧ g 23 = bA m0

/-- A literal's value. -/
def litOf : Sym → Nat
  | .lit v => v
  | _ => 0

/-- The nibbles' words are the table's bytes. -/
theorem labW_bytes : ∀ w ∈ labW, w.r = 3 ∧ w.n = 8 ∧ w.v = .lit (litOf w.v) ∧
    ∀ i < 8, (reduceNibbles ++ reduceNibbles)[w.off + i]? = some (Sym.byteOf (BitVec.ofNat 64 (litOf w.v)) i) := by
  decide +kernel

end

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-! ## The base regions -/

/-- The base regions' addresses: the frame, the message, the environment, the nibbles. -/
abbrev baseB (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 728, 736), (reg m0 .rdi, 96), (reg m0 .rsi, 40), (lab nibL, 32)]

theorem nib_facts (hI : Inp S R fullPairs identity eq values index m0) :
    NoWrap (lab nibL) 32 ∧ Mapped m0.dmem (lab nibL) 32 ∧
      Apart (lab nibL) 32 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ Apart (lab nibL) 32 (reg m0 .rdi) 96 := by
  obtain ⟨⟨-, ⟨hm, hnw, hap⟩, -⟩, hra⟩ := nib_table hI
  have hl : (reduceNibbles ++ reduceNibbles).length = 32 := by decide
  rw [hl] at hm hnw hap
  refine ⟨hnw, hm, hap, ?_⟩
  by_contra hc
  obtain ⟨x, h1, h2⟩ := common_of_not_apart (by decide) (by decide) hc
  exact hra x ⟨_, List.mem_singleton_self _, (inRange_iff hnw).mpr h1⟩
    ⟨_, List.mem_singleton_self _, (inRange_iff hI.msgOff.1).mpr h2⟩

/-- The frame: not wrapping, data memory, every byte the call's own stack, none outer memory. -/
theorem frame_facts (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) :
    NoWrap (rspOf m0 - BitVec.ofNat 64 728) 736 ∧ Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 728) 736 ∧
      ∀ i < 736, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 728 + BitVec.ofNat 64 i) ∧
        ¬Out S m0 (rspOf m0 - BitVec.ofNat 64 728 + BitVec.ofNat 64 i) := by
  have := stack_facts hI
  have h728 := rsp_sub hI hS
  have hS0 := rsp_sub hI (le_refl S)
  refine ⟨by unfold NoWrap; rw [h728]; omega, fun i hi => ?_, fun i hi => ⟨?_, ?_⟩⟩
  · have e : rspOf m0 - BitVec.ofNat 64 728 + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 728 + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h728]; omega), toNat_add_ofNat _ _ (by rw [hS0]; omega), h728, hS0]
      omega
    rw [e]
    exact hI.stack.2.2 _ (by omega)
  · rw [scratchRet_iff hI, toNat_add_ofNat _ _ (by rw [h728]; omega), h728]; omega
  · rw [Out_iff hI hS, toNat_add_ofNat _ _ (by rw [h728]; omega), h728]; omega

theorem obj_env (hI : Inp S R fullPairs identity eq values index m0) : Obj S m0 (reg m0 .rsi) 40 :=
  hI.obj (reg m0 .rsi, 40) (by simp [objs])

/-- **The base regions are well formed**: each not wrapping and data memory; the frame and the
message apart from each other and from the read-only ones. -/
theorem base_wf (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) :
    (∀ x ∈ baseB m0, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2, ¬Out S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (∀ x ∈ baseB m0, x ≠ (rspOf m0 - BitVec.ofNat 64 728, 736) →
        Apart (rspOf m0 - BitVec.ofNat 64 728) 736 x.1 x.2) ∧
      (∀ x ∈ baseB m0, x ≠ (reg m0 .rdi, 96) → Apart (reg m0 .rdi) 96 x.1 x.2) := by
  have := stack_facts hI
  have h728 := rsp_sub hI hS
  have hS0 := rsp_sub hI (le_refl S)
  obtain ⟨fn, fm, fs⟩ := frame_facts hI hS
  obtain ⟨nn, nm, ns, nmsg⟩ := nib_facts hI
  have he := obj_env hI
  have mn := hI.msgOff.1
  have ms := hI.msgOff.2
  have sym : ∀ {a b : BitVec 64} {n n' : Nat}, Apart a n b n' → Apart b n' a n := fun h => by
    unfold Apart at h ⊢; omega
  -- the frame apart from what is apart from the stack's `S + 8` bytes
  have fstk : ∀ {a : BitVec 64} {n : Nat}, Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart (rspOf m0 - BitVec.ofNat 64 728) 736 a n := fun h => by
    unfold Apart at h ⊢; rw [hS0] at h; rw [h728]; omega
  have fe : Apart (rspOf m0 - BitVec.ofNat 64 728) 736 (reg m0 .rsi) 40 :=
    sym (obj_apart he (by decide) (by decide) (.inl fun i hi => (fs i hi).1))
  have me : Apart (reg m0 .rdi) 96 (reg m0 .rsi) 40 := by
    unfold NoWrap at mn
    exact sym (obj_apart he (by decide) (by decide) (.inr fun i hi => (msg_iff hI).mpr
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)))
  refine ⟨fun x hx => ?_, fun x hx hne => ?_, fun x hx hne => ?_⟩
  · simp only [baseB, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fn, fm, fun i hi => (fs i hi).2⟩
    · refine ⟨mn, hI.msgMap, fun i hi ho => ?_⟩
      dsimp only at hi ho
      unfold Apart at ms; unfold NoWrap at mn
      rw [Out_iff hI hS, toNat_add_ofNat _ _ (by omega)] at ho; rw [hS0] at ms; omega
    · refine ⟨he.1, he.2.1, fun i hi ho => (obj_byte hI hS (o := (reg m0 .rsi, 40)) (by simp [objs]) hi).2 ?_⟩
      exact ho
    · refine ⟨nn, nm, fun i hi ho => ?_⟩
      dsimp only at hi ho
      unfold Apart at ns; unfold NoWrap at nn
      rw [Out_iff hI hS, toNat_add_ofNat _ _ (by omega)] at ho; rw [hS0] at ns; omega
  · simp only [baseB, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact fstk ms
    · exact fe
    · exact fstk ns
  · simp only [baseB, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact sym (fstk ms)
    · exact absurd rfl hne
    · exact me
    · exact sym nmsg

/-! ## The entry -/

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 728 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 728 r

theorem g0_18 : g0 m0 18 = lab nibL := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by decide⟩]
  rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} : (entry.envAt k (g0 m0) d).regions = baseB m0 := by
  show [(g0 m0 17, 736), (g0 m0 5, 96), (g0 m0 4, 40), (g0 m0 18, 32)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show (4 : Nat) = Reg64.rsi.idx from rfl,
    g0_reg, g0_18]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hf, ha0, ha1⟩ := base_wf hI hS
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  have mem : ∀ r b n, (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) → (b, n) ∈ baseB m0 :=
    fun r b n h => by rw [hr] at h; exact List.mem_of_getElem? h
  refine ⟨fun r b n h => (hf _ (mem r b n h)).1, fun r b n h i hi => (hf _ (mem r b n h)).2.1 i hi,
    fun r r' b b' n n' hw hne h h' => ?_⟩
  have hw' : r ∉ [2, 3] := hw
  have hb' := mem r' b' n' h'
  rw [hr] at h h'
  have ap : Apart b n b' n' := by
    match r, h with
    | 0, h =>
      cases h
      exact ha0 _ hb' fun e => hne (by
        match r', h' with
        | 0, _ => rfl
        | 1, h' => cases h'; simp at e
        | 2, h' => cases h'; simp at e
        | 3, h' => cases h'; simp at e)
    | 1, h =>
      cases h
      exact ha1 _ hb' fun e => hne (by
        match r', h' with
        | 1, _ => rfl
        | 0, h' => cases h'; simp at e
        | 2, h' => cases h'; simp at e
        | 3, h' => cases h'; simp at e)
    | 2, _ => simp at hw'
    | 3, _ => simp at hw'
  exact ap

/-- **At the entry.** -/
theorem entry_at (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) :
    AtR k S m0 entry (fun _ _ => True) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hf, -, -⟩ := base_wf hI hS
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  refine At2.entry2 (entry_wf hI hS) (fun w hw i hi => ?_) (fun r b n h i hi => ?_)
    ⟨⟨hI.df, fun _ _ => rfl⟩, trivial⟩
  · have hb := entry_label_base (fsz := 728) (rest := [(Reg64.rdi.idx, 96), (Reg64.rsi.idx, 40)])
      (labs := elabs) (lw := labW) (ret := 0) (ro := [2, 3]) (bd := []) (m0 := m0) (k := k) (j := 0) (by decide)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hb
    obtain ⟨h3, h8, hv, hby⟩ := labW_bytes w hw
    rw [h8] at hi
    rw [h3, hb, hv]
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (hby i hi)
    have := (nib_table hI).1.1 _ hlt
    rw [heq] at this
    exact this
  · have h' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := h
    rw [hr] at h'
    exact (hf _ (List.mem_of_getElem? h')).2.2 i hi

theorem fixed_next {F : Nat} {g : Nat → BitVec 64} (hf : Fixed m0 F g) {σ : List (Nat × Sym)} {env : Env}
    (hv : env.vars = g) (h18 : σ.all (fun q => decide (18 ≤ q.1)) = true) : Fixed m0 F (gOf σ env) :=
  hf.of_low fun j hj => by rw [ProverAsm.Bus.X64.FoldWindow.gOf_low h18 hj, hv]

omit [Host] in
theorem edge_low {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) : σ.all (fun q => decide (18 ≤ q.1)) = true := by
  simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1

/-- **From the entry to the window width's and the full pairs' words.** -/
theorem entry_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtR k S m0 s11 (Q11 m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hI hS
  refine At2.walk hp hA (cuts := [s11.i]) (jt := jt) wE ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok := eE_11
  have b2 : (entry.envAt k (g0 m0) m0).base 2 = reg m0 .rsi := Env.base_eq (n := 40) (by rw [entry_regions]; rfl)
  have ho : (reg m0 .rsi, 40) ∈ objs m0 identity eq values := by simp [objs]
  have w : ∀ j, j + 8 ≤ 40 → (entry.envAt k (g0 m0) m0).load 2 j 8 = word m0.dmem (off (reg m0 .rsi) j) :=
    fun j hj => load_obj hI hS (d := m0) (fun _ _ => rfl) rfl ho hj (by rw [b2])
  have hσ := σ_eE
  have g22 : gOf (σE wE.S0 s11 4 20) (entry.envAt k (g0 m0) m0) 22 = aA m0 := by
    rw [hσ, gOf_some (T := .load 2 0 8) rfl]
    show (entry.envAt k (g0 m0) m0).load 2 0 8 = _
    rw [w 0 (by decide)]
    simp [aA, off]
  have g23 : gOf (σE wE.S0 s11 4 20) (entry.envAt k (g0 m0) m0) 23 = bA m0 := by
    rw [hσ, gOf_some (T := .load 2 8 8) rfl]
    exact w 8 (by decide)
  have hf := fixed_next (env := entry.envAt k (g0 m0) m0) hA.fixed rfl (edge_low hok)
  have hBd : ((0 : Nat), (0 : Nat), (728 : Nat)) ∈ s11.dirty := List.mem_singleton_self _
  have hro : ∀ r < s11.rs.length, 4 ≤ r → r ∈ s11.ro := by decide
  have hnro : ∀ r < s11.rs.length, r ∉ s11.ro → r = 0 ∨ r = 1 := by decide
  have hdrop : s11.rs.drop 4 = [(22, 8), (23, 8)] := rfl
  refine .done _ ⟨_, rstep hI hS hA rfl rfl (fun q hq => by cases hq) hBd rfl rfl rfl hm hpc
    hok (fresh_obj hI hS (hA.kept.trans (hm.kept_ro hA.wf)) hf rfl rfl hro hnro rfl ?_)
    (fun q hq => by cases hq) ⟨g22, g23⟩⟩
  rw [hdrop]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨by rw [g22]; exact hI.obj (aA m0, 8) (by simp [objs]), by decide⟩
  · exact ⟨by rw [g23]; exact hI.obj (bA m0, 8) (by simp [objs]), by decide⟩

end

end ProverAsm.Bus.X64.Rms
