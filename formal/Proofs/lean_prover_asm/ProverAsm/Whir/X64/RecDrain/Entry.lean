module

public import ProverAsm.Runtime.Hole
public import ProverAsm.Whir.X64.RecDrain.Kit
public import ProverAsm.Whir.X64.FoldRows.Vars
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.RecDrain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# The trampoline: the entry

The entry cut (`Cut2.entry`: the frame, the environment, the table) from `Pre` (`entry_at`); the
ghosts of the bases the code reaches only through loaded pointers placed there (`At2.vars`), and
the walk to `pre` (`entry_step`), where the view `v`, the closures, the vectors' words,
`WORKER_ID` and the worker's slot become regions.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- At `pre`: the runtime at the entry, the bases placed. -/
def PP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : Prm) (c : Claim) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ RtH rt σ0 m0 σ0 d ∧ Bases P c g

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 112 labs

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 112 := by rw [g0, entryG_low (by decide)]; rfl
theorem g0_5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 112 .rdi
theorem g0_18 : g0 m0 18 = tabA := by unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 112, 120), (reg m0 .rdi, 16), (tabA, 16)] := by
  show [(g0 m0 17, 120), (g0 m0 5, 16), (g0 m0 18, 16)] = _
  rw [g0_17, g0_5, g0_18]

/-- The entry's regions are `regs0`'s first three. -/
theorem entry_regs0 (hpre : Pre rt S P c σ0 m0) {d : MachineData} {i : Nat} (hi : i < 3) :
    (entry.envAt k (g0 m0) d).regions[i]? = (regs0 m0 P c)[i]? := by
  rw [entry_regions, hpre.1]
  match i, hi with
  | 0, _ | 1, _ | 2, _ => rfl

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 112) (by omega)
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · have hr : r < 3 := by have := regions_lt (B := entry.toCut) hb; simpa [entry, Cut2.entry, Cut.entry, labs] using this
    rw [entry_regs0 hpre hr] at hb
    rcases regs0_cases hpre (by omega) hb with ⟨-, rfl, rfl⟩ | ⟨-, h, -⟩
    · rw [hlo]; omega
    · exact h
  · have hr : r < 3 := by have := regions_lt (B := entry.toCut) hb; simpa [entry, Cut2.entry, Cut.entry, labs] using this
    rw [entry_regs0 hpre hr] at hb
    rcases regs0_cases hpre (by omega) hb with ⟨-, rfl, rfl⟩ | ⟨-, -, h⟩
    · intro i hi
      have := hpre.2.2.2.1.2.2 (S - 112 + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 112 + i) =
        rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
            toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
          omega] at this
    · exact fun i hi => (h i hi).1
  · have hr : r < 3 := by have := regions_lt (B := entry.toCut) hb; simpa [entry, Cut2.entry, Cut.entry, labs] using this
    have hr' : r' < 3 := by have := regions_lt (B := entry.toCut) hb'; simpa [entry, Cut2.entry, Cut.entry, labs] using this
    rw [entry_regs0 hpre hr] at hb
    rw [entry_regs0 hpre hr'] at hb'
    have hro' : r ∉ ro0 := fun h => hro (by
      simp only [ro0, List.mem_cons, List.not_mem_nil, or_false] at h
      show r ∈ [1, 2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    exact regs0_apart hpre hS (by omega) (by omega) hne (.inl hro') hb hb'

omit [Host] in
theorem tab0_byte : ∀ i (h : i < 8), ProverAsm.Whir.X64.FoldRows.shuffleA[i]'(by
    simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega) =
    byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) i := by decide

omit [Host] in
theorem tab1_byte : ∀ i (h : i < 8), ProverAsm.Whir.X64.FoldRows.shuffleA[8 + i]'(by
    simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega) =
    byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1) i := by decide

/-- **At the entry.** -/
theorem entry_at (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) :
    At2 k m0 112 (Out σ0 S m0) noH entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨htb, -⟩ := inv_tab hpre.2.2.2.2.2.2.1
  refine At2.entry2 (entry_wf hpre hS) (fun wr hw i hi => ?_) (fun r b n hr i hi => ?_)
    hpre.2.2.2.2.2.2.2.1
  · have hb2 : ((Cut2.entry 112 [(5, 16)] labs labW 0 [1, 2]).envAt k
        (entryG m0 112 labs) m0).base 2 = tabA := entry_label_base (j := 0) (by decide)
    simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only at hi ⊢
      rw [hb2, Nat.zero_add, htb i (by simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega),
        tab0_byte i hi]
      rfl
    · simp only at hi ⊢
      rw [hb2, htb (8 + i) (by simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega),
        tab1_byte i hi]
      rfl
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    have hr3 : r < 3 := by
      have := regions_lt (B := entry.toCut) hr; simpa [entry, Cut2.entry, Cut.entry, labs] using this
    rw [entry_regs0 hpre hr3] at hr'
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    rcases regs0_cases hpre (by omega) hr' with ⟨-, rfl, rfl⟩ | ⟨-, -, hm⟩
    · have hfr : (rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 112 + i := by
        rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
      exact (frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.2
    · exact (hm i hi).not_out hpre

/-- The ghosts after the entry: the bases the code reaches through loaded pointers. -/
def gE (m0 : MachineData) (P : Prm) (c : Claim) (j : Nat) : BitVec 64 :=
  if j = 21 then P.rc else if j = 22 then P.mc else if j = 23 then P.pv + 8#64
  else if j = 24 then P.ev + 8#64 else if j = 25 then P.cell else if j = 26 then P.slot c.worker
  else g0 m0 j

/-- The ghosts `gE` places. -/
def pE (j : Nat) : Bool := decide (21 ≤ j ∧ j ≤ 26)

/-- The edge from the entry to `pre`: the view. -/
def σP : List (Nat × Sym) := [(20, .load 1 0 8)]

/-- A byte of the entry's frame range `[0, 112)`. -/
theorem entry_lim (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {g : Nat → BitVec 64} (h17 : g 17 = g0 m0 17)
    {d : MachineData} {a : BitVec 64} (h : InLim (entry.envAt k g d) [(0, 0, 112)] a) :
    (rspOf m0).toNat - 112 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  have hb' : some (g 17, 120) = some (b, sz) := hb
  rw [h17, g0_17] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  dsimp only at h1 h2
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
  omega

/-- **From the entry to `pre`.** -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 112 (Out σ0 S m0) noH pre (PP rt σ0 m0 P c) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hA0 := entry_at (k := k) hpre hS
  have hv : ∀ i, pE i = false → gE m0 P c i = g0 m0 i := fun i hi => by
    simp only [pE, decide_eq_false_iff_not] at hi
    unfold gE
    repeat' split
    all_goals first | omega | rfl
  have hA := hA0.vars (p := pE) (g' := gE m0 P c) (by decide +kernel) (fun i hi => by
      simp only [pE, decide_eq_false_iff_not]; omega) hv (by decide +kernel) rfl
    hpre.2.2.2.2.2.2.2.1
  have h17 : gE m0 P c 17 = g0 m0 17 := hv 17 rfl
  have h5 : gE m0 P c 5 = g0 m0 5 := hv 5 rfl
  have h18 : gE m0 P c 18 = g0 m0 18 := hv 18 rfl
  have hfr : ∀ {d : MachineData} {a : BitVec 64}, InLim (entry.envAt k (gE m0 P c) d) [(0, 0, 112)] a →
      (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ scratchRet m0 S a := fun h => by
    obtain ⟨h1, h2⟩ := entry_lim hpre hS h17 h
    obtain ⟨h1', h2', -⟩ := frame_ok hpre hS h1 h2
    exact ⟨h1', h2', frame_stack hpre hS h1 h2⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E0 := entry.envAt k (gE m0 P c) m0 with hE0
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 112)]) (by decide +kernel)
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- the view
  have hv20 : gOf σP E0 20 = P.v := by
    show E0.load 1 0 8 = P.v
    have hb1 : E0.regions[1]? = some (P.data, 16) := by
      show some (gE m0 P c 5, 16) = _; rw [h5, g0_5, hpre.1]
    have hw0 : WordAt E0.mem0 (P.data + BitVec.ofNat 64 0) 8 P.v.toNat := by
      rw [show P.data + BitVec.ofNat 64 0 = P.data by simp]; exact hpre.2.2.2.2.2.2.1.1
    rw [load_word (off := 0) hb1 hw0]
    simp
  have hg : ∀ j, j ≠ 20 → gOf σP E0 j = gE m0 P c j := fun j hj => by
    show (sv σP j).eval E0 = _
    simp only [sv, σP, List.lookup, show (j == 20) = false from by simpa using hj]
    rfl
  have hb : Bases P c (gOf σP E0) := by
    refine ⟨hv20, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hg _ (by decide)] <;> rfl
  have e17 : gOf σP E0 17 = rspOf m0 - BitVec.ofNat 64 112 := by rw [hg 17 (by decide), h17, g0_17]
  have e5 : gOf σP E0 5 = P.data := by rw [hg 5 (by decide), h5, g0_5, hpre.1]
  have e18 : gOf σP E0 18 = tabA := by rw [hg 18 (by decide), h18, g0_18]
  have hkr : KeptR σ0 S m0 P c st'.data.dmem := fun a ha _ =>
    hso a fun h => ha.2.2 (hfr h).2.2
  refine .done _ ⟨_, At2.toRel <| hA.next (B := pre) hm hpc (σ := σP) (p := 3) (lim := [(0, 0, 112)])
    (by decide +kernel) ?_ (alEnv_ok hpre hS (by decide +kernel) e17 e5 e18 hb hkr)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨hm.df.trans hpre.2.2.2.2.2.2.2.1,
      ⟨RtAt.frame (d := m0) ⟨hpre.2.2.2.2.2.2.2.2.1, ⟨hpre.2.2.2.2.2.2.2.2.2.1.1, hpre.2.2.2.2.2.2.2.2.2.1.2, rfl, rfl⟩,
        fun a h => .inl h⟩ hso hk
        (fun a h ho => (hfr h).2.1 ho) (fun l hl i hi h => got_apart hpre (.inr (hfr h).2.2) hl hi rfl),
        HoleKept.of_sameOutside hso fun _ h => (hfr h).1⟩,
      hb⟩⟩
  -- the new regions
  intro r hr b n hbr
  have hr10 : r < 10 := by have := regions_lt (B := pre.toCut) hbr; simpa [pre, rs0] using this
  have hreg : ∀ {i : Nat}, i < 10 → (pre.regions (gOf σP E0))[i]? = (regs0 m0 P c)[i]? :=
    fun hi => regions_eq (by decide +kernel) e17 e5 e18 hb hi
  rw [hreg hr10] at hbr
  obtain ⟨-, hnw, hmine⟩ := (regs0_cases hpre hr10 hbr).resolve_left (by omega)
  refine ⟨fun i hi => hk _ (hmine i hi).1, hnw, fun r2 b2 n2 hne hb2 hro => ?_,
    fun _ i hi => (hmine i hi).not_out hpre, fun h => by cases h⟩
  have hr2 : r2 < 10 := by have := regions_lt (B := pre.toCut) hb2; simpa [pre, rs0] using this
  rw [hreg hr2] at hb2
  exact regs0_apart hpre hS hr10 hr2 (Ne.symm hne) hro hbr hb2

end

end

end ProverAsm.Whir.X64.RecDrain
