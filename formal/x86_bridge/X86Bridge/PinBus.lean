module

public import X86Bridge.PinBusDefs

/-!
# P8: the bus, `ProveOpen.bus`, from its sub-phases

`bus_match_model`: `prove_balance`'s model (`Bus.balance`) is a `Match` of `verifyBusBalance` beside `busFast`, the
results in `busRel`, given the sub-phases' statements (`BusPins`: `HeadOk`, P8a `LeavesPin`, `BalanceOk`, P8b
`GkrPin`, P8c `BdryPin`, P8d `SharePin`) and `formal/`'s completeness (`BusFollowsD`). The grind is taken by
`Match.grind` (zero bits: `Match.grind0`), the rest by `match_of_sim`: the Rust's rest simulates `busRestS`, which
follows the verifier.

`bus_match`: `ProveOpen.bus` for any `D` whose `balance` is the model (`BalanceIs`), `buR := buRel toB`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete
open X86Bridge.BatchAD (vE)
open X86.Model (V)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.LeafBalanceModel (In Out Blk)

/-! ## Grinding bits -/

theorem log2_pow_sub_one {D : Nat} (hD : 1 ≤ D) : Nat.log2 (2 ^ D - 1) = D - 1 := by
  have h1 : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hD
  have hne : 2 ^ D - 1 ≠ 0 := by omega
  apply Nat.le_antisymm
  · have := (Nat.log2_lt hne).2 (show 2 ^ D - 1 < 2 ^ D by omega)
    omega
  · refine (Nat.le_log2 hne).2 ?_
    have e : 2 ^ D = 2 * 2 ^ (D - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    have : 1 ≤ 2 ^ (D - 1) := Nat.one_le_two_pow
    omega

/-- **`bus_grinding_bits`** is the Rust's `mu - 3`. -/
theorem busGrindingBits_eq (D : Nat) : busGrindingBits D = X86.Pilot.LeafBalanceModel.busBits D := by
  unfold busGrindingBits grindingBits X86.Pilot.LeafBalanceModel.busBits
  have hs : 128 - securityBits = 3 := rfl
  rw [hs]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rfl
  · have h2 : ¬2 ^ D ≤ 1 := by
      have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hD
      omega
    simp only [h2, ↓reduceIte]
    rw [log2_pow_sub_one hD]
    omega

/-! ## The splits -/

theorem require_bind_true {α : Type} {c : Prop} [Decidable c] (h : c) (f : Unit → VerifierProgram α) :
    (VerifierProgram.require c).bind f = f () := by
  simp only [VerifierProgram.require, h, ↓reduceIte]
  rfl

theorem assertM_true {α : Type} {b : Bool} (h : b = true) (f : Unit → Mv α) :
    (X86.Pilot.LeafBalanceModel.assertM b).bind f = f () := by
  subst h
  rfl

theorem afterLeaves_eq (C : X86.Pilot.LeafBalanceModel.Callees) (I : In) (alpha : List V) (beta : V) :
    X86.Pilot.LeafBalanceModel.afterLeaves C I alpha beta =
      (gkrPartM I alpha beta).bind (X86.Pilot.LeafBalanceModel.bdryM C I alpha beta) := by
  unfold X86.Pilot.LeafBalanceModel.afterLeaves gkrPartM
  simp only [X86.Pilot.WitPModel.bind_assoc]

/-! ## `busFast` and `busFastD` -/

/-- A script's result dropped does not change `alongside`. -/
theorem alongside_bind_ret {β γ : Type} [Inhabited γ] (u : Unit) :
    ∀ (S : Script β) (P : VerifierProgram γ),
      Script.alongside P (S.bind fun _ => .ret u) = Script.alongside P S := by
  intro S
  induction S with
  | ret b => intro P; cases P <;> rfl
  | send x k ih =>
    intro P
    cases P <;> simp only [Script.bind, Script.alongside, ih]
  | sample k ih =>
    intro P
    cases P <;> simp only [Script.bind, Script.alongside, ih]
  | grind o k ih =>
    intro P
    cases P <;> simp only [Script.bind, Script.alongside, ih]
  | commit w k ih =>
    intro P
    cases P <;> simp only [Script.bind, Script.alongside, ih]
  | query k ih =>
    intro P
    cases P <;> simp only [Script.bind, Script.alongside, ih]

/-- `busFast` is `busFastD`, its data dropped. -/
theorem busFast_eq (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) :
    busFast L cols = (busFastD L cols).bind fun _ => .ret () := by
  unfold busFastD busRestS bdryS shareS
  simp only [Script.bind_assoc']
  rfl

/-! ## The composition -/

/-- **The bus's statements**: the sub-phases' and `formal/`'s completeness, on the model's input `I`. -/
structure BusPins (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (I : In) : Prop where
  head : HeadOk L I
  leaves : LeavesPin L cols I
  balance : BalanceOk L cols
  gkr : GkrPin L cols I
  bdry : BdryPin L cols I
  share : SharePin L I
  follows : BusFollowsD L cols

/-- The model after the grind. -/
def busRestM (I : In) : Mv Out :=
  (Mv.sampleN 16).bind fun alpha => Mv.sampleE.bind fun beta =>
    X86.Pilot.LeafBalanceModel.afterLeaves X86.Model.LeanVmCore.Bus.callees I alpha beta

/-- **The Rust's rest is `busRestS`'s moves.** -/
theorem sim_rest {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {I : In} (h : BusPins L cols I) :
    Sim (OutRel L) (busRestM I) (busRestS L cols) := by
  unfold busRestM busRestS
  refine (sim_sampleN 16).bind' fun alpha w hw => ?_
  obtain ⟨rfl, hl⟩ := hw
  refine sim_sampleE.bind' fun beta b hb => ?_
  subst hb
  rw [afterLeaves_eq]
  refine (h.gkr h.leaves h.balance alpha beta hl).bind' fun zeta g hg => ?_
  obtain ⟨hgz, hzl⟩ := hg
  rw [hgz]
  refine (h.bdry zeta hzl).bind' fun cl u hcl => ?_
  refine (h.share alpha zeta hl hzl).bind' fun _ r _ => ?_
  refine .ret ⟨rfl, rfl, ?_, hzl, hcl⟩
  exact hgz

/-- **P8 at the model**: `prove_balance` beside the bus phase, given its statements. -/
theorem bus_match_model {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {I : In} (h : BusPins L cols I)
    {Q : Out → BusResult → BusResult → Trees → Prop}
    {ts : Trees} (hQ : ∀ o d, OutRel L o d → Q o (busOfData L cols d) (busOfData L cols d) ts) :
    Match Q ts false (X86.Model.LeanVmCore.Bus.balance I.trees I.cols) (verifyBusBalance computedBytecodeValue L)
      (Script.alongside (verifyBusBalance computedBytecodeValue L) (busFast L cols)) := by
  obtain ⟨hc16, hmu1, hmu2, hmu0, h64⟩ := h.head
  rw [busFast_eq, alongside_bind_ret]
  obtain ⟨restP, hP⟩ : ∃ restP, verifyBusBalance computedBytecodeValue L =
      (VerifierProgram.require (busD L < 64)).bind fun _ =>
        (VerifierProgram.grindProofOfWork (busGrindingBits (busD L))).bind fun _ => restP := ⟨_, rfl⟩
  have hM : X86.Model.LeanVmCore.Bus.balance I.trees I.cols =
      (X86.Pilot.StackOpenModel.Mv.grindE (X86.Pilot.LeafBalanceModel.busBits (busD L))).bind
        fun _ => busRestM I := by
    show X86.Pilot.LeafBalanceModel.proveBalance X86.Model.LeanVmCore.Bus.callees I = _
    unfold X86.Pilot.LeafBalanceModel.proveBalance
    rw [assertM_true (decide_eq_true (show 16 ≤ I.cols.length ∧
      (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 1)).mu = (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 0)).mu ∧
      (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 2)).mu ≤ (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 0)).mu from
        ⟨hc16, hmu1.trans hmu0.symm, hmu0 ▸ hmu2⟩))]
    rw [hmu0]
    rfl
  have hF := h.follows
  unfold BusFollowsD busFastD at hF
  unfold busFastD
  rw [hP, require_bind_true h64] at hF ⊢
  rw [hM]
  have hQ' : ∀ (o : Out) (d : BusData) (b : BusResult), OutRel L o d →
      (fun (_ : Commits) (d : BusData) (b : BusResult) => b = busOfData L cols d) [] d b → Q o b b ts := by
    intro o d b ho hb
    subst hb
    exact hQ o d ho
  rw [← busGrindingBits_eq]
  by_cases hb : busGrindingBits (busD L) = 0
  · rw [hb] at hF ⊢
    have e1 : (Script.grindBits 0).bind (fun _ => busRestS L cols) = busRestS L cols := rfl
    have e2 : (VerifierProgram.grindProofOfWork 0).bind (fun _ => restP) = restP := rfl
    rw [e1, e2] at hF
    rw [e1, e2]
    exact .grind0 (match_of_sim hQ' (sim_rest h) hF (Or.inl rfl))
  · have e1 : (Script.grindBits (busGrindingBits (busD L))).bind (fun _ => busRestS L cols) =
        .grind false (busRestS L cols) := by
      simp only [Script.grindBits, hb, ↓reduceIte, Script.grindS]
      rfl
    have e2 : (VerifierProgram.grindProofOfWork (busGrindingBits (busD L))).bind (fun _ => restP) =
        .grind (busGrindingBits (busD L)) restP := by
      simp only [VerifierProgram.grindProofOfWork, hb, ↓reduceIte]
      rfl
    rw [e1, e2] at hF
    rw [e1, e2]
    have hlt : busGrindingBits (busD L) < 64 := by
      rw [busGrindingBits_eq]
      unfold X86.Pilot.LeafBalanceModel.busBits
      omega
    exact .grind (Nat.pos_of_ne_zero hb) hlt
      (match_of_sim hQ' (sim_rest h) hF (Or.inr ⟨_, rfl⟩))

/-! ## `ProveOpen.bus` -/

section

variable {D : X86.Model.LeanVmCore.Prover.Deps} {G : X86.Pilot.NodeAggModel.Guest}

/-- **`prove`'s `balance` is `prove_balance`'s model**, at the blocks `blk` and the columns `cls` the witness gives,
its result read through `toB`. -/
def BalanceIs (D : X86.Model.LeanVmCore.Prover.Deps) (blk : D.C.Wt → List (List Blk))
    (cls : D.C.In → D.C.Wt → List (List (BitVec 64))) (toB : Out → D.C.Bu) : Prop :=
  ∀ x w, D.C.balance x w = (X86.Model.LeanVmCore.Bus.balance (blk w) (cls x w)).bind fun o => .ret (toB o)

/-- **`buR`**: `busRel` of the model's result. -/
def buRel (toB : Out → D.C.Bu) (E : Env D G) (bu : D.C.Bu) (bus' bus : BusResult) : Prop :=
  ∃ o, bu = toB o ∧ busRel E o bus' bus

/-- **`ProveOpen.bus`** (P8) at `buR := buRel toB`, given the sub-phases' statements on each node's run. -/
theorem bus_match {blk : D.C.Wt → List (List Blk)} {cls : D.C.In → D.C.Wt → List (List (BitVec 64))}
    {toB : Out → D.C.Bu} (hB : BalanceIs D blk cls toB)
    (hP : ∀ E : Env D G, BusPins E.W.layout E.W.cols ⟨blk E.wt, cls E.x E.wt⟩) :
    ∀ E : Env D G, Match (fun bu bus' bus nt => buRel toB E bu bus' bus ∧ nt = E.trees0) E.trees0 false
      (D.C.balance E.x E.wt) (verifyBusBalance computedBytecodeValue E.W.layout)
      (Script.alongside (verifyBusBalance computedBytecodeValue E.W.layout) (busFast E.W.layout E.W.cols)) := by
  intro E
  rw [hB]
  refine match_map toB (bus_match_model (I := ⟨blk E.wt, cls E.x E.wt⟩) (hP E) fun o d ho => ?_)
  exact ⟨⟨o, rfl, rfl, d, ho, rfl⟩, rfl⟩

end

end X86Bridge.Pin

end
