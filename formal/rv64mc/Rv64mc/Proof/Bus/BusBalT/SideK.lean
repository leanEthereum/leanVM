/-
  Rv64mc.Proof.Bus.BusBalT.SideK

  What the side loop keeps of `LInv`'s heap facts across its calls. Across `add_scaled` into one of the forms
  (template label 740): every word below `W` (`NEXT` at `M0`) lies outside its `OutT` (`low_out`), so `Since` is kept
  (`since_add`, `low_keep`), and the totals `TotOk` (`totOk_keep`, from `fsep_add`'s third conjunct: a piece after is
  one before or above `NEXT` before, where the totals' buffer is not). Across any other memory change that keeps
  every piece (every word the forms' facts read lies in a piece), the forms' facts read alike (`fsep_congr`);
  `pieces_congr` bundles them with the totals, `pieces_low` for a memory agreeing below `NEXT`.

  ## Main definitions

  * `Pieces`

  ## Main results

  * `low_out`, `low_keep`, `since_add`, `totOk_keep`, `fsep_congr`, `pieces_congr`, `pieces_low`
-/

import Rv64mc.Proof.Bus.BusBalT.SideF

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

variable {env : Env}

/-- **A word below `W` is outside `add_scaled`'s `OutT`** at the `Form` `s0` of the `Vec<Form>` `o`: its header
    and its terms' buffer are pieces, at or above `W`. -/
theorem low_out {W P : Word} {n o s0 : Nat} {M : MachineState} (hF : FSep env W M P n)
    (hBF : BusFormsT env M P n) (ho : o < n) (hs : s0 < (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat)
    {c : Word} (hc : c.toNat < W.toNat) :
    ¬ InRange (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)) 24 c ∧
      ¬ InRange (vecPtr M (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)))
        (40 * (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0))).toNat) c := by
  have hNx := (env.next M).isLt
  have hB : (vecPtr M (P + BitVec.ofNat 64 (24 * o))).toNat +
      24 * (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat ≤ (env.next M).toNat := by
    rcases (vecT_buf (hBF.2 o ho).1).1 with h | ⟨-, h, -⟩
    · omega
    · unfold Env.Live at h; omega
  have e : (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)).toNat =
      (vecPtr M (P + BitVec.ofNat 64 (24 * o))).toNat + 24 * s0 := toNat_add_ofNat (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold InRange at h
    have := (hF.1 c (.inr (.inl ⟨o, ho, ⟨by omega, by omega⟩⟩))).1
    omega
  · have := (hF.1 c (.inr (.inr ⟨o, s0, ho, hs, .inl h⟩))).1
    omega

/-- **Every word below `W` kept by `add_scaled`** into a `Form` of the forms, from its frame (`fsep_add`'s `hk`). -/
theorem low_keep {W P : Word} {n o s0 : Nat} {M M' : MachineState} (hF : FSep env W M P n)
    (hBF : BusFormsT env M P n) (hW : W.toNat ≤ (env.next M).toNat) (ho : o < n)
    (hs : s0 < (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat)
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat →
      ¬ InRange (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)) 24 c →
      ¬ InRange (vecPtr M (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)))
        (40 * (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0))).toNat) c →
      M'.getMem c = M.getMem c) :
    ∀ c : Word, c.toNat < W.toNat → M'.getMem c = M.getMem c := fun c hc =>
  hk c (by omega) (low_out hF hBF ho hs hc).1 (low_out hF hBF ho hs hc).2

/-- **`Since` kept** by a memory agreeing below `NEXT` at the snapshot, `NEXT` no lower. -/
theorem since_add {m M0 M M' : MachineState} (hS : Since env m M0 M)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hlow : ∀ c : Word, c.toNat < (env.next M0).toNat → M'.getMem c = M.getMem c) : Since env m M0 M' :=
  ⟨by have := hS.1; omega, fun a h1 h2 => (hlow a h2).trans (hS.2 a h1 h2)⟩

/-- **`TotOk` kept** by a memory agreeing on the totals' header and pointer copy, `NEXT` no lower, every piece after
    one before or at or above `NEXT` before (where the totals' buffer is not). -/
theorem totOk_keep {top W P : Word} {n k : Nat} {M M' : MachineState} (hT : TotOk env top W M P n k)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hh : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → M'.getMem c = M.getMem c)
    (h68 : M'.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64))
    (hp : ∀ b, FPiece M' P n b → FPiece M P n b ∨ (env.next M).toNat ≤ b.toNat) :
    TotOk env top W M' P n k := by
  obtain ⟨hV, hl, h6, hb⟩ := hT
  obtain ⟨ep, el, ec⟩ := hdr3 (vecT_lt hV) hh
  refine ⟨vecT_keep hV hN hh, by rw [el]; exact hl, by rw [h68, ep]; exact h6, ?_⟩
  rw [ep, ec]
  rcases hb with h | ⟨hW, hb⟩
  · exact .inl h
  · refine .inr ⟨hW, fun b hin hP => ?_⟩
    rcases hp b hP with h' | h'
    · exact hb b hin h'
    · obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := hV
      rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
      unfold InRange at hin
      rcases h3 with h3 | ⟨-, h3, -⟩
      · omega
      · unfold Env.Live at h3; omega

/-- **The forms' facts read alike** by a memory agreeing on every piece, `NEXT` no lower: every word they read
    lies in a piece. -/
theorem fsep_congr {W P : Word} {n : Nat} {M M' : MachineState} (hF : FSep env W M P n)
    (hBF : BusFormsT env M P n) (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ c : Word, FPiece M P n c → M'.getMem c = M.getMem c) :
    FSep env W M' P n ∧ BusFormsT env M' P n ∧ ∀ b, FPiece M' P n b ↔ FPiece M P n b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hNx := (env.next M).isLt
  have hP : n ≠ 0 → P.toNat + 24 * n ≤ (env.next M).toNat := fun hn => by
    rcases hBF.1 with h | ⟨-, -, h⟩
    · omega
    · exact h
  have eE : ∀ i, i < n → (P + BitVec.ofNat 64 (24 * i)).toNat = P.toNat + 24 * i := fun i hi =>
    toNat_add_ofNat (by have := hP (by omega); omega)
  have hB : ∀ i, i < n → (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat = 0 ∨
      (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat + 24 * (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat ≤
        (env.next M).toNat := fun i hi => by
    rcases (vecT_buf (hBF.2 i hi).1).1 with h | ⟨-, h, -⟩
    · exact .inl h
    · unfold Env.Live at h; exact .inr (by omega)
  have eH : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat =
        (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat + 24 * s := fun i s hi hs' =>
    toNat_add_ofNat (by rcases hB i hi with h | h <;> omega)
  have hA : ∀ i, i < n → vecPtr M' (P + BitVec.ofNat 64 (24 * i)) = vecPtr M (P + BitVec.ofNat 64 (24 * i)) ∧
      vecLen M' (P + BitVec.ofNat 64 (24 * i)) = vecLen M (P + BitVec.ofNat 64 (24 * i)) ∧
      vecCap M' (P + BitVec.ofNat 64 (24 * i)) = vecCap M (P + BitVec.ofNat 64 (24 * i)) := fun i hi => by
    have e := eE i hi
    have hPn := hP (by omega)
    exact hdr3 (by omega) fun c hc1 hc2 => hk c (.inl ⟨by omega, by omega⟩)
  have hAw : ∀ i, i < n → ∀ c : Word, (P + BitVec.ofNat 64 (24 * i)).toNat ≤ c.toNat →
      c.toNat < (P + BitVec.ofNat 64 (24 * i)).toNat + 24 → M'.getMem c = M.getMem c := fun i hi c hc1 hc2 => by
    have e := eE i hi
    have hPn := hP (by omega)
    exact hk c (.inl ⟨by omega, by omega⟩)
  have hH : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      ∀ c : Word, (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat ≤ c.toNat →
        c.toNat < (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat + 24 →
        M'.getMem c = M.getMem c := fun i s hi hs' c hc1 hc2 => by
    have e := eH i s hi hs'
    have hBi := (hB i hi).resolve_left (by omega)
    exact hk c (.inr (.inl ⟨i, hi, by omega, by omega⟩))
  have hT : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      ∀ c : Word, InRange (vecPtr M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)))
        (40 * (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat) c →
        M'.getMem c = M.getMem c := fun i s hi hs' c hc => hk c (.inr (.inr ⟨i, s, hi, hs', .inl hc⟩))
  have hFF : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      ∀ b, FormFoot M' (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b ↔
        FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b := fun i s hi hs' => by
    have e := eH i s hi hs'
    have hBi := (hB i hi).resolve_left (by omega)
    obtain ⟨-, ⟨-, -, b3, -⟩, b5⟩ := ((hBF.2 i hi).2 s hs').1
    rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at b3
    refine foot_congr b5 (hdr3 (by omega) (hH i s hi hs')) ?_ (hT i s hi hs')
    rcases b3 with b | ⟨-, b, -⟩
    · omega
    · unfold Env.Live at b; omega
  have piece : ∀ b, FPiece M' P n b ↔ FPiece M P n b := by
    intro b
    unfold FPiece
    refine or_congr Iff.rfl (or_congr (exists_congr fun i => ?_) (exists_congr fun i => exists_congr fun s => ?_))
    · refine ⟨fun ⟨hi, hb⟩ => ⟨hi, ?_⟩, fun ⟨hi, hb⟩ => ⟨hi, ?_⟩⟩
      · rwa [(hA i hi).1, (hA i hi).2.1] at hb
      · rwa [(hA i hi).1, (hA i hi).2.1]
    · refine ⟨fun ⟨hi, hs', hb⟩ => ?_, fun ⟨hi, hs', hb⟩ => ?_⟩
      · rw [(hA i hi).1] at hb
        rw [(hA i hi).2.1] at hs'
        exact ⟨hi, hs', (hFF i s hi hs' b).1 hb⟩
      · refine ⟨hi, by rwa [(hA i hi).2.1], ?_⟩
        rw [(hA i hi).1]
        exact (hFF i s hi hs' b).2 hb
  refine ⟨⟨fun b hb => ?_, fun i hi => ?_, fun i i' hii hi' => ?_, fun i s b hi hs' hb => ?_,
    fun i s i' s' b hi hi' hs' hs'' hne hb hb' => ?_⟩, ⟨?_, fun i hi => ?_⟩, piece⟩
  · have := h1 b ((piece b).1 hb); omega
  · rw [(hA i hi).1, (hA i hi).2.1]; exact h2 i hi
  · unfold Layout.FromElemVecFormT.BufApart
    rw [(hA i (by omega)).1, (hA i (by omega)).2.1, (hA i' hi').1, (hA i' hi').2.1]
    exact h3 i i' hii hi'
  · rw [(hA i hi).1] at hb
    rw [(hA i hi).2.1] at hs'
    have h := (hFF i s hi hs' b).1 hb
    refine ⟨(h4 i s b hi hs' h).1, fun i' hi'' => ?_⟩
    rw [(hA i' hi'').1, (hA i' hi'').2.1]
    exact (h4 i s b hi hs' h).2 i' hi''
  · rw [(hA i hi).1] at hb
    rw [(hA i' hi').1] at hb'
    rw [(hA i hi).2.1] at hs'
    rw [(hA i' hi').2.1] at hs''
    exact h5 i s i' s' b hi hi' hs' hs'' hne ((hFF i s hi hs' b).1 hb) ((hFF i' s' hi' hs'' b).1 hb')
  · rcases hBF.1 with h | ⟨h, h', h''⟩
    · exact .inl h
    · exact .inr ⟨h, h', by omega⟩
  · refine ⟨vecT_keep (hBF.2 i hi).1 hN (hAw i hi), fun s hs' => ?_⟩
    rw [(hA i hi).1]
    rw [(hA i hi).2.1] at hs'
    have e := eH i s hi hs'
    have hBi := (hB i hi).resolve_left (by omega)
    have hlc := ((hBF.2 i hi).2 s hs').1.2.2
    exact ((hBF.2 i hi).2 s hs').keep hN (fun c h1' h2' => hH i s hi hs' c h1' h2')
      fun c h1' h2' => hT i s hi hs' c ⟨h1', by omega⟩

/-- **`LInv`'s heap facts at the forms `P`** (`n` `Vec<Form>`s) and the totals (`k` pushed), pieces at or above
    `W`. -/
def Pieces (env : Env) (top W : Word) (M : MachineState) (P : Word) (n k : Nat) : Prop :=
  FSep env W M P n ∧ BusFormsT env M P n ∧ TotOk env top W M P n k

/-- **`Pieces` read alike** by a memory agreeing on every piece and on the totals' header and pointer copy, `NEXT`
    no lower. -/
theorem pieces_congr {top W P : Word} {n k : Nat} {M M' : MachineState} (h : Pieces env top W M P n k)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ c : Word, FPiece M P n c → M'.getMem c = M.getMem c)
    (hh : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → M'.getMem c = M.getMem c)
    (h68 : M'.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64)) :
    Pieces env top W M' P n k := by
  obtain ⟨hF, hBF, hT⟩ := h
  obtain ⟨hF', hBF', hp⟩ := fsep_congr hF hBF hN hk
  exact ⟨hF', hBF', totOk_keep hT hN hh h68 fun b hb => .inl ((hp b).1 hb)⟩

/-- **`Pieces` read alike** by a memory agreeing below `NEXT` (every piece lies there) and on the totals' header
    and pointer copy, `NEXT` no lower. -/
theorem pieces_low {top W P : Word} {n k : Nat} {M M' : MachineState} (h : Pieces env top W M P n k)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat → M'.getMem c = M.getMem c)
    (hh : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → M'.getMem c = M.getMem c)
    (h68 : M'.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64)) :
    Pieces env top W M' P n k :=
  pieces_congr h hN (fun c hc => hk c (h.1.1 c hc).2) hh h68

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.pieces_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.pieces_congr
