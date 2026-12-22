module

public import ProverAsm.Commit.X64.Merkle.Facts

/-!
# `MerkleBuilder::new`'s edges: what every edge uses

- `ROk`: a byte of a cut's region is `Ent` or a byte of a block the run allocated (the box's slot);
  `regs_rs0`, `regs_rsL`: every cut's regions are;
- `rtf_walk`: a walk keeps the runtime (`RtF`);
- `callEff_rt`: a runtime call from a cut is a `CallEff`;
- `Next`: what a step from a cut reaches: the end, or a cut of smaller measure.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- A byte of a cut's region: `Ent`, or a byte of a block the run allocated. -/
def ROk [Kraken.Labels] (Srt : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Prop :=
  Ent Srt σ0 m0 a ∨ ∃ b n i, Blk σ0 m0 σ b n ∧ i < n ∧ a = b + BitVec.ofNat 64 i

/-- What a step from cut `j` reaches: `new`'s end, or a cut of smaller measure. -/
def Next [Host] (k : Nat) (rt : Runtime) (S Srt lanes : Nat) (σ0 : RtState) (m0 : MachineData)
    (nl rw dw lw : Nat) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) (st' : MachineState) : Prop :=
  Done rt S lanes nl rw dw lw σ0 m0 st' ∨ ∃ j' g', At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) (node j')
    (fact rt σ0 m0 nl rw dw lw j') g' st' ∧ μ j' g' st'.data < μ j g d

end

public section

variable [Host] {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData} {nl rw dw lw : Nat}

theorem ROk.notOwn {σ : RtState} {d : DataMem} (hf : RtF rt σ0 m0 σ d) {a : BitVec 64}
    (h : ROk Srt σ0 m0 σ a) : ¬σ.own a := by
  rcases h with h | ⟨b, n, i, hb, hi, rfl⟩
  · exact ent_notOwn hf h
  · exact hf.apart _ hb.live i hi

/-- A byte of a region is none of the callees' stack's. -/
theorem ROk.notStack (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ : RtState}
    {a : BitVec 64} (h : ROk Srt σ0 m0 σ a) :
    ¬InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) a := by
  rcases h with h | ⟨b, n, i, hb, hi, rfl⟩
  · exact h.2.2
  · intro hs
    have := stack_m0 hpre hS hs
    exact hb.not_mem this.2 this.1 hi rfl


/-- **The GOT slots' ghosts** of a cut with the label regions `labs0` at the regions `2`-`5`. -/
theorem gotG_of {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) H c P g st) (hl : c.labels = labs0)
    (hrs : c.rs.take 6 = rs0) : GotG g := by
  obtain ⟨g1, g2, g3, g4⟩ := gotLabel_eq
  have hb : ∀ j < 4, (c.envAt k g st.data).base (2 + j) = g (18 + j) := fun j hj => by
    have : (c.rs.take 6)[2 + j]? = some (18 + j, 8) := by
      rw [hrs]; rcases j with _ | _ | _ | _ | j <;> first | rfl | omega
    rw [List.getElem?_take_of_lt (by omega)] at this
    exact Env.base_eq (n := 8) (by show (c.regions g)[2 + j]? = _; rw [Cut.regions_get, this]; rfl)
  have hlk : ∀ j < 4, c.S.labels.lookup (labs0[j]!).1 = some (2 + j) := fun j hj => by
    show c.labels.lookup _ = _
    rw [hl]
    rcases j with _ | _ | _ | _ | j <;> first | rfl | omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hb 0 (by decide), hA.m.labels _ _ (hlk 0 (by decide)), gotAddr, g1]; rfl
  · rw [← hb 1 (by decide), hA.m.labels _ _ (hlk 1 (by decide)), gotAddr, g2]; rfl
  · rw [← hb 2 (by decide), hA.m.labels _ _ (hlk 2 (by decide)), gotAddr, g3]; rfl
  · rw [← hb 3 (by decide), hA.m.labels _ _ (hlk 3 (by decide)), gotAddr, g4]; rfl

/-- The arguments' registers. -/
theorem NewPre.args (hpre : NewPre rt S σ0 nl rw dw lw m0) :
    (reg m0 .rsi).toNat = nl ∧ (reg m0 .rdx).toNat = rw ∧ (reg m0 .rcx).toNat = dw ∧ (reg m0 .r8).toNat = lw ∧
      8 * rw < 2 ^ 64 ∧ 8 * dw < 2 ^ 64 ∧ 8 * lw < 2 ^ 64 :=
  hpre.2.2.2.2.2.2.2.2.2

/-- **The regions of a cut with the regions `rs0`.** -/
theorem regs_rs0 (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {g : Nat → BitVec 64}
    (hfix : Fixed m0 608 g) (hgot : GotG g) {c : Cut2} (hc : c.rs = rs0) (σ : RtState) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n, ROk Srt σ0 m0 σ (b + BitVec.ofNat 64 i) :=
  fun r b n hr i hi => .inl (ent_rs0 hpre hS hfix hgot (r := r) (by rw [← hr, Cut.regions, hc]) hi)

/-- **The regions of a cut with the regions `rsL`**: and the box's slot `j`. -/
theorem regs_rsL (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {g : Nat → BitVec 64}
    (hfix : Fixed m0 608 g) (hgot : GotG g) {c : Cut2} (hc : c.rs = rsL) {σ : RtState}
    (hbox : Box σ0 m0 nl σ g) {j : Nat} (hj : j < kOf nl + 1)
    (h42 : g 42 = g 30 + BitVec.ofNat 64 (16 * j)) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n, ROk Srt σ0 m0 σ (b + BitVec.ofNat 64 i) := by
  intro r b n hr i hi
  by_cases hr6 : r < 6
  · refine .inl (ent_rs0 hpre hS hfix hgot (r := r) ?_ hi)
    rw [← hr, Cut.regions, hc, rsL, List.map_append, List.getElem?_append_left (by simpa [rs0] using hr6)]
  · rw [Cut.regions, hc] at hr
    rcases r with _ | _ | _ | _ | _ | _ | _ | r
    all_goals first | omega | simp [rsL, rs0] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine .inr ⟨g 30, _, 16 * j + i, hbox.blk, by omega, ?_⟩
    rw [h42, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A walk keeps the runtime**: its writes, in ranges `lim` of the cut's regions, are none of the
runtime's. -/
theorem rtf_walk {σ : RtState} {env : Env} {S' : SState} {d' : MachineData}
    (hf : RtF rt σ0 m0 σ env.mem0) (hwf : env.WFRo) (hm : Match env S' d')
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S' lim = true)
    (hfit : ∀ q ∈ lim, ∀ (b : BitVec 64) (sz : Nat), env.regions[q.1]? = some (b, sz) → q.2.2 ≤ sz)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, ROk Srt σ0 m0 σ (b + BitVec.ofNat 64 i)) :
    RtF rt σ0 m0 σ d'.dmem := by
  refine rtF_frame hf (hm.kept_ro hwf) (hm.sameOutside_within hwf hlim) fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hle := hfit q hq b sz hb
  have ha := Env.addr_in_ro hwf hb (a := a) (by omega)
  rw [ha]
  exact (hreg q.1 b sz hb (a.toNat - b.toNat) (by omega)).notOwn hf

/-- **A runtime call from a cut** (RSP at the frame's base) is a `CallEff`, its footprint the runtime's
memory, the callee's scratch stack and what was not data memory. -/
theorem callEff_rt (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {E : Env}
    {σ σ' : RtState} {d1 d2 : MachineData} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    {clim : List (Nat × Nat × Nat)} (hpost : RtPost rt Srt σ σ' (fun _ ↦ False) d1 d2)
    (hk0 : Kept m0.dmem d1.dmem) (hf : RtF rt σ0 m0 σ d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608)
    (hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n, ROk Srt σ0 m0 σ (b + BitVec.ofNat 64 i)) :
    CallEff E (Out Srt σ0 m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 Srt a ∨ (fun _ ↦ False) a ∨ (d1.dmem.get? a).isNone) d1 d2 :=
  CallEff.of_rtpost hpost hk0 (fun a h => (hf.own a h).imp_left Or.inl)
    (fun a h => .inl (.inr (scratch_sub hpre hS hrsp (Nat.le_max_left _ _) h))) (fun _ h => h.elim) hmap
    fun r b n hr i hi h => by
      have hok := hreg r b n hr i hi
      rcases h with h | h | h
      · exact hok.notOwn hf h
      · exact hok.notStack hpre hS (scratch_sub hpre hS hrsp (Nat.le_max_left _ _) h)
      · exact h

end

end ProverAsm.Commit.X64.Merkle
