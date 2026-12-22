module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopExit
public meta import ProverX64V3Clmul.KeccakGkr.Prove.WalksLoop

/-!
# `Witness::prove`'s moves before `open` (x86-64)

After the scratch's drops (`c2020`) the code moves `eq`'s `Vec` (code offset `496` to `192`) and
the `AtInstance` (`344` to `576`) and sets the span's tag, reaching `c2032` with `open`'s stack
arguments' region born: `move_step`, from `LoopX` with no block left to `P2032`.

`movedOk`: the walk wrote, from region `0`'s byte `od`, the `n` bytes the cut knew from `os`, which
`moved_of_ok` turns into the bytes' equality.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (VecEAt at')

@[expose] public section

/-- The walk's writes `ws` give region `0`'s `n` bytes from `od` the cut's known words' bytes from
`os`. -/
def movedOk (ws known : List Write) (od os n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite 0 (od + i) ws with
    | some (v, t) => known.any fun w ↦ w.r == 0 && Nat.ble w.off (os + i) &&
        Nat.blt (os + i) (w.off + w.n) && w.v == v && os + i - w.off == t
    | none => false

/-- The ranges the moves write: the `AtInstance`'s and `eq`'s new places, the span's fields. -/
def limMove : List (Nat × Nat × Nat) := [(0, 592, 664), (0, 208, 232), (0, 136, 144), (0, 104, 112)]

end

public section

theorem mv_eq : movedOk w2020.S0.mem c2020.S.known 208 512 24 = true := by heavy_decide
theorem mv_ai : movedOk w2020.S0.mem c2020.S.known 592 360 72 = true := by heavy_decide
theorem ww2020 : writesWithin w2020.S0 limMove = true := by heavy_decide

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **The moved bytes**: those the walk wrote are the ones the cut knew. -/
theorem moved_of_ok {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hb0 : (A.envAt k g st.data).regions[0]? = some (c.base, 2016)) {od os n : Nat}
    (hod : od + n ≤ 2016) (hok : movedOk S.mem A.S.known od os n = true) :
    ∀ i < n, st1.data.dmem.get? (fa c od + BitVec.ofNat 64 i) =
      st.data.dmem.get? (fa c os + BitVec.ofNat 64 i) := by
  intro i hi
  have h := List.all_eq_true.mp hok i (List.mem_range.mpr hi)
  rw [add_add_ofNat, hm.mem 0 c.base 2016 hb0 (od + i) (by omega)]
  unfold memByte
  split at h
  · rename_i v t hf
    rw [hf]
    obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨hr, hlo⟩, hhi⟩, hv⟩, ht⟩ := hc
    have hk := hA.m.known w hw (os + i - w.off) (by omega)
    rw [hr, Env.base_eq hb0, show w.off + (os + i - w.off) = os + i by omega, hv, ht] at hk
    rw [add_add_ofNat]
    exact hk.symm
  · exact absurd h (by simp)

omit [Host] in
/-- **`open`'s moved arguments in their new places** (`eq` at `e'`, the `AtInstance` at `i'`), their
headers' bytes moved and their blocks kept. -/
theorem movedAt_reloc [Kraken.Labels] {a : OpenMoved} {e i e' i' : Nat} {d d' : DataMem}
    (h : MovedAt c a e i d)
    (he : ∀ j < 24, d'.get? (fa c e' + BitVec.ofNat 64 j) = d.get? (fa c e + BitVec.ofNat 64 j))
    (hi : ∀ j < 72, d'.get? (fa c i' + BitVec.ofNat 64 j) = d.get? (fa c i + BitVec.ofNat 64 j))
    (hbl : ∀ p, InRegions a.taken p → d'.get? p = d.get? p) : MovedAt c a e' i' d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hfa : ∀ o j, fa c o + BitVec.ofNat 64 j = fa c (o + j) := fun o j ↦ add_add_ofNat _ _ _
  have h8' : ∀ o, fa c o + 8#64 = fa c (o + 8) := fun o ↦ hfa o 8
  have hT : ∀ x, x ∈ a.taken → ∀ p, InRange x.1 x.2 p → d'.get? p = d.get? p :=
    fun x hx p hp ↦ hbl p ⟨x, hx, hp⟩
  have hblk : ∀ x ∈ a.taken, ∀ (o n : Nat), ∀ p, InRange x.1 x.2 p →
      (InRange (fa c o) n p ∨ InRegions [x] p) ∧ d'.get? p = d.get? p :=
    fun x hx o n p hp ↦ ⟨.inr ⟨x, List.mem_singleton_self _, hp⟩, hT x hx p hp⟩
  have mT : ∀ x, x = vecBlock a.eb ∨ x = vecBlock a.sb ∨ x = vecBlock a.cb ∨ x = vecBlock a.bb →
      x ∈ a.taken := fun x hx ↦ by simp only [OpenMoved.taken, List.mem_cons]; tauto
  have hw : ∀ o o' n k v, k + 8 ≤ n →
      (∀ j < n, d'.get? (fa c o' + BitVec.ofNat 64 j) = d.get? (fa c o + BitVec.ofNat 64 j)) →
      WordAt d (fa c (o + k)) 8 v → WordAt d' (fa c (o' + k)) 8 v := fun o o' n k v hk hm h ↦
    wordAt_shift h fun j hj ↦ by
      rw [hfa, hfa, Nat.add_assoc, Nat.add_assoc, ← hfa o', ← hfa o]; exact hm _ (by omega)
  have hhd : ∀ o o' n k, k + 24 ≤ n →
      (∀ j < n, d'.get? (fa c o' + BitVec.ofNat 64 j) = d.get? (fa c o + BitVec.ofNat 64 j)) →
      ∀ x, ∀ j < 24, (InRange (fa c o') n (fa c (o' + k) + BitVec.ofNat 64 j) ∨
        InRegions [x] (fa c (o' + k) + BitVec.ofNat 64 j)) ∧
        d'.get? (fa c (o' + k) + BitVec.ofNat 64 j) = d.get? (fa c (o + k) + BitVec.ofNat 64 j) :=
    fun o o' n k hk hm x j hj ↦ by
      rw [hfa, hfa, Nat.add_assoc, Nat.add_assoc, ← hfa o', ← hfa o]
      exact ⟨.inl (inRange_of_lt _ (by omega)), hm _ (by omega)⟩
  have q1 := hhd e e' 24 0 (by norm_num) he (vecBlock a.eb)
  have q2 := hhd i i' 72 0 (by norm_num) hi (vecBlock a.sb)
  simp only [Nat.add_zero] at q1 q2
  have v1 := vecEAt_reloc (b := a.eb) h1 h2 (by rw [h8']; exact h3) q1
    (hblk _ (mT _ (.inl rfl)) e' 24)
  have v2 := vecEAt_reloc (b := a.sb) h4 h5 (by rw [h8']; exact h6) q2
    (hblk _ (mT _ (.inr (.inl rfl))) i' 72)
  have v3 := vecEAt_reloc (b := a.cb) h7 h8 (by rw [h8', Nat.add_assoc]; exact h9)
    (hhd i i' 72 24 (by norm_num) hi (vecBlock a.cb)) (hblk _ (mT _ (.inr (.inr (.inl rfl)))) i' 72)
  have v4 := vecEAt_reloc (b := a.bb) h10 h11 (by rw [h8', Nat.add_assoc]; exact h12)
    (hhd i i' 72 48 (by norm_num) hi (vecBlock a.bb)) (hblk _ (mT _ (.inr (.inr (.inr rfl)))) i' 72)
  have w1 := hw e e' 24 0 _ (by norm_num) he h2
  have w3 := hw i i' 72 0 _ (by norm_num) hi h5
  simp only [Nat.add_zero] at w1 w3
  exact ⟨v1, w1, hw e e' 24 8 _ (by norm_num) he h3, v2, w3, hw i i' 72 8 _ (by norm_num) hi h6,
    v3, hw i i' 72 24 _ (by norm_num) hi h8, hw i i' 72 32 _ (by norm_num) hi h9,
    v4, hw i i' 72 48 _ (by norm_num) hi h11, hw i i' 72 56 _ (by norm_num) hi h12⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
