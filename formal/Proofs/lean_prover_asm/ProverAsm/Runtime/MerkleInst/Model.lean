module

public import ProverAsm.Runtime.MerkleInst.Kept

/-!
# The model's steps on memory, and the representation after a step

`absorbStep`'s climb and arrival against `memStep`'s (`absorbStep_node_eq`, `absorbStep_arrive_eq`),
the nodes memory holds (`NodesAt`), and `rep_after`: a step that writes only the builder keeps `Rep`
once memory represents the stepped builder.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-! ## The model's steps on memory -/

section Model

variable {cx : Ctx} {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}

/-- A climb's step: the model's climb and the memory's place agree. -/
theorem absorbStep_node_eq {st : Builder} (hN : st.numLeaves = N) (hl : st.lanes = cx.sh.lanes)
    (d : DataMem) (fuel level first n : Nat) :
    absorbStep cx.π (.node (fuel + 1) level first n) st =
      (st.climb cx.π level (climbArgs cx N level first n).1 n (climbArgs cx N level first n).2,
        (memStep cx base uptr N cut (.node (fuel + 1) level first n) d).2) := by
  by_cases h : n = N >>> level
  · simp [absorbStep, memStep, climbArgs, Builder.width, hN, h]
  · simp [absorbStep, memStep, climbArgs, Builder.width, hN, hl, h]

/-- An arrival's step, with memory's counter the model's. -/
theorem absorbStep_arrive_eq {st : Builder} (hN : st.numLeaves = N) (d : DataMem)
    (fuel level first n : Nat)
    (hw : wordOf d (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 =
      st.units level (first / min unitNodes (N >>> level)))
    (hin : InUnits N level (first / min unitNodes (N >>> level))) :
    absorbStep cx.π (.arrive fuel level first n) st =
      ({ st with units := fun l u ↦ if l = level ∧ u = first / min unitNodes (N >>> level) then
          st.units level (first / min unitNodes (N >>> level)) + n else st.units l u },
        (memStep cx base uptr N cut (.arrive fuel level first n) d).2) := by
  simp only [absorbStep, memStep, Builder.width, hN, hw, hin, true_and]

/-- A claimed block's step's place, on memory. -/
theorem memStep_claimed_pc (β : Nat) (rows : List (List UInt8)) (hlen : rows.length = 2 ^ cx.sh.b)
    (hcb : cut ≤ cx.sh.b) (d : DataMem) :
    (memStep cx base uptr N cut (.claimed (β * 2 ^ cx.sh.b) rows) d).2 =
      .node 64 cut (β * 2 ^ (cx.sh.b - cut)) (2 ^ (cx.sh.b - cut)) := by
  simp only [memStep, hlen]
  by_cases h0 : cut = 0
  · subst h0; simp
  · rw [ite_eq_right h0, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_mul_div_pow hcb,
      Nat.pow_div hcb (by decide)]

theorem mem_levelNodes {j lo hi j' i : Nat} : (j', i) ∈ levelNodes j lo hi ↔ j' = j ∧ lo ≤ i ∧ i < hi := by
  simp only [levelNodes, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2⟩; exact ⟨i - lo, by omega, rfl, by omega⟩

theorem mem_climbNodes {level first n height j i : Nat} :
    (j, i) ∈ climbNodes level first n height ↔
      ∃ d, 1 ≤ d ∧ d ≤ height ∧ j = level + d ∧ first / 2 ^ d ≤ i ∧ i < (first + n) / 2 ^ d := by
  simp only [climbNodes, List.mem_flatMap, List.mem_range, mem_levelNodes]
  constructor
  · rintro ⟨e, he, h1, h2, h3⟩; exact ⟨e + 1, by omega, by omega, h1, h2, h3⟩
  · rintro ⟨d, h0, hd, h1, h2, h3⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    exact ⟨e, by omega, h1, h2, h3⟩

/-- Memory holds each node of the tree: the specification's digest where `W`, else `d0`'s bytes. -/
def NodesAt (cx : Ctx) (base : BitVec 64) (N cut : Nat) (d0 d : DataMem) (W : Nat → Nat → Prop) :
    Prop :=
  ∀ j i, InTree N cut j i → ∀ k < 32, d.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) =
    if W j i then some (nodeByte cx j i k) else d0.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k)

theorem nodesAt_of_rep {d0 d : DataMem} {st : Builder} (hg : Good cx.π cx.word st)
    (h : RepMem base uptr N cut d0 d st) : NodesAt cx base N cut d0 d st.Written := by
  intro j i hin k hk
  rw [h.nodes_eq j i hin k hk]
  cases hv : st.nodes j i with
  | none => simp [Written, hv]
  | some v => simp [Written, hv, nodeByte, hg j i v hv]

theorem nodes_eq_of_nodesAt {d0 d : DataMem} {st : Builder} (hg : Good cx.π cx.word st)
    (h : NodesAt cx base N cut d0 d st.Written) :
    ∀ j i, InTree N cut j i → ∀ k < 32,
      d.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) =
        match st.nodes j i with
        | some v => some ((digestBytes v).getD k 0)
        | none => d0.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) := by
  intro j i hin k hk
  rw [h j i hin k hk]
  cases hv : st.nodes j i with
  | none => simp [Written, hv]
  | some v => simp [Written, hv, nodeByte, hg j i v hv]

/-- Nodes written on top of memory that holds `W`: it holds `W` with them. -/
theorem nodesAt_putNodes
    (hap : ∀ j i j' i', InTree N cut j i → InTree N cut j' i' → (j, i) ≠ (j', i') →
      ∀ k < 32, ¬ InRange (nodeAddr base N cut j' i') 32 (nodeAddr base N cut j i + BitVec.ofNat 64 k))
    {d0 d : DataMem} {W W' : Nat → Nat → Prop} (l : List (Nat × Nat)) (h : NodesAt cx base N cut d0 d W)
    (hW : ∀ j i, InTree N cut j i → (W' j i ↔ W j i ∨ (j, i) ∈ l)) :
    NodesAt cx base N cut d0 (putNodes cx base N cut d l) W' := by
  intro j i hin k hk
  rw [putNodes_get_node hap hin hk l d, h j i hin k hk]
  by_cases hm : (j, i) ∈ l
  · simp [hm, (hW j i hin).mpr (.inr hm)]
  · by_cases hw : W j i
    · simp [hm, hw, (hW j i hin).mpr (.inl hw)]
    · have : ¬ W' j i := fun h' ↦ ((hW j i hin).mp h').elim hw hm
      simp [hm, hw, this]

/-- Memory that agrees on the builder's bytes holds the same nodes. -/
theorem nodesAt_congr {d0 d d' : DataMem} {W : Nat → Nat → Prop}
    (he : ∀ q, InBuilder base uptr N cut q → d'.get? q = d.get? q) (h : NodesAt cx base N cut d0 d W) :
    NodesAt cx base N cut d0 d' W := fun j i hin k hk ↦ by
  rw [he _ (.inl ⟨j, i, hin, inRange_add hk⟩)]; exact h j i hin k hk

end Model

/-! ## The representation after a step -/

section After

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
  {Arena Free : BitVec 64 → Prop} {first : Nat}

theorem begun_congr {a b : Nat → AbsorbPc} (h : ∀ t, AtStart (a t) ↔ AtStart (b t)) :
    Begun cx a ↔ Begun cx b :=
  ⟨fun ⟨t, ht, h'⟩ ↦ ⟨t, ht, fun hb ↦ h' ((h t).mpr hb)⟩,
    fun ⟨t, ht, h'⟩ ↦ ⟨t, ht, fun ha ↦ h' ((h t).mp ha)⟩⟩

theorem out_congr {a b : Nat → AbsorbPc} (h : Begun cx a ↔ Begun cx b) : Out cx p d0 a = Out cx p d0 b := by
  have e : Begun cx a = Begun cx b := propext h
  funext q; simp only [Out, e]

theorem outFlags_congr {a b : Nat → AbsorbPc} {g : Nat} (h : AtStart (a g) ↔ AtStart (b g)) :
    OutFlags a g = OutFlags b g := by
  have e : AtStart (a g) = AtStart (b g) := propext h
  simp only [OutFlags, e]

theorem atStart_upd {pcs : Nat → AbsorbPc} {t : Nat} {pc : AbsorbPc} (h0 : ¬ AtStart (pcs t))
    (h1 : ¬ AtStart pc) (t' : Nat) : AtStart (upd pcs t pc t') ↔ AtStart (pcs t') := by
  by_cases ht : t' = t
  · subst ht; simp only [upd, ↓reduceIte]; exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h0⟩
  · simp only [upd, ht, ↓reduceIte]

/-- The claims' states after claim `c`'s step that holds `t` at `pc` (no other claim holds it). -/
theorem loc_after {ls : Claim → MLoc} {pcs : Nat → AbsorbPc} {c : Claim} {t : Nat} {pc : AbsorbPc}
    (hL : Loc first ls pcs) (ht : t ∈ Ctx.claimBlocks first c) (hfree : ∀ c', c' ≠ c → ls c' t = none)
    (hns : ¬ AtStart pc) :
    Loc first (fun c' ↦ if c' = c then setAt (ls c) t (some pc) else ls c') (upd pcs t pc) := by
  refine ⟨fun c'' t'' pc'' h ↦ ?_, fun t'' hall ↦ ?_⟩
  · by_cases hc : c'' = c
    · subst hc
      simp only [↓reduceIte] at h
      by_cases htt : t'' = t
      · subst htt
        rw [setAt_same] at h
        cases h
        exact ⟨ht, by simp [upd], hns⟩
      · rw [setAt_ne _ _ htt] at h
        obtain ⟨h1, h2, h3⟩ := hL.1 c'' t'' pc'' h
        exact ⟨h1, by simp [upd, htt, h2], h3⟩
    · simp only [hc, ↓reduceIte] at h
      have htt : t'' ≠ t := fun e ↦ by subst e; rw [hfree c'' hc] at h; cases h
      obtain ⟨h1, h2, h3⟩ := hL.1 c'' t'' pc'' h
      exact ⟨h1, by simp [upd, htt, h2], h3⟩
  · have htt : t'' ≠ t := fun e ↦ by
      subst e; have := hall c; simp at this
    have hall' : ∀ c', ls c' t'' = none := fun c' ↦ by
      have := hall c'
      by_cases hc : c' = c
      · subst hc; simpa [setAt_ne _ _ htt] using this
      · simpa [hc] using this
    simpa [upd, htt] using hL.2 t'' hall'

/-- **The representation after a step that writes only the builder**: memory `d'` agrees with `d`
off the builder and represents the builder `x'.1`, which a run reaches; claim `c` moved its task `t`
from `pc` to `pc'`, neither a first step, no other claim holding `t`. -/
theorem rep_after (hL : Layout p base uptr N cut Arena Free) {d d' : DataMem} {ls : Claim → MLoc}
    {x x' : MerkleConf} {c : Claim} {t : Nat} {pc' : AbsorbPc}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x) (ht : t ∈ Ctx.claimBlocks first c)
    (hfree : ∀ c', c' ≠ c → ls c' t = none) (h0 : ¬ AtStart (x.2 t)) (h1 : ¬ AtStart pc')
    (hx' : x'.2 = upd x.2 t pc') (hM : RepMem base uptr N cut d0 d' x'.1)
    (he : ∀ q, ¬ InBuilder base uptr N cut q → d'.get? q = d.get? q)
    (hrun : ∃ B0 C B φ, cx.Run x' B0 C B φ) :
    Rep cx p base uptr N cut d0 Arena Free first
      (d', fun c' ↦ if c' = c then setAt (ls c) t (some pc') else ls c') x' := by
  obtain ⟨-, hO, hP, hF, hLoc, -⟩ := hR
  have hat : ∀ t', AtStart (x'.2 t') ↔ AtStart (x.2 t') := by rw [hx']; exact atStart_upd h0 h1
  have hhdr : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ he _ (hL.hdr i hi).1
  have hw : ∀ o n, o + n ≤ mbBytes → wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
    fun o n hon ↦ wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact hhdr _ (by omega)
  have honce : OnceDone p d' ↔ OnceDone p d := by
    simp only [OnceDone]; rw [hw mbOnce 4 (by decide)]
  have hptr : flagsPtr p d' = flagsPtr p d := by
    simp only [flagsPtr]; rw [hw mbFlagsPtr 8 (by decide)]
  have hlen : flagsLen p d' = flagsLen p d := hw mbFlagsLen 8 (by decide)
  refine ⟨hM, fun q h1' h2 h3 h4 ↦ ?_, fun i hi ↦ ?_, fun ho ↦ ?_,
    by rw [hx']; exact loc_after hLoc ht hfree h1, hrun⟩
  · rw [he q h1', hO q h1' h2 h3 h4, out_congr (begun_congr hat)]
  · show (d'.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome
    rw [hhdr _ (by unfold mbFlagsPtr mbBytes; omega)]; exact hP i hi
  · obtain ⟨hnw, har, hb⟩ := hF (honce.mp ho)
    rw [hptr, hlen]
    refine ⟨hnw, har, fun i hi ↦ ?_⟩
    rw [he _ (hL.arena _ (har i hi)), hb i hi, outFlags_congr (hat i)]

end After

end MerkleInst

end

end ProverAsm.Runtime
