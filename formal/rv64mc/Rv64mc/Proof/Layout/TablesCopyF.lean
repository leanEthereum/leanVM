/-
  Rv64mc.Proof.Layout.TablesCopyF

  The copies of `tables` (function 175) into its buffer `B` with values (`TablesT.Copy.mstep` again, `mstepF`): each
  `memcpy(B + 80 c, S, 72)` moves the frame `Table`'s values (`TV.move`), and neither it nor the tag's store writes
  another `Table` or below `NEXT` off the block, so every value built is kept. At the return (`fin_okF`) the six
  `Table`s of the buffer give `tables`' functional postcondition (`PostF`): each `Vec<E>` the Model's padding, each
  `Flushes` the Model's flushes.

  ## Main definitions

  * `PostF`, `SpecF`, `specW`

  ## Main results

  * `ofF`, `mstepF`, `fin_okF`
-/

import Rv64mc.Proof.Layout.TablesT.Tail
import Rv64mc.Proof.Layout.TablesTV

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.TablesBaseT

variable {env : Env}

/-- **The functional postcondition of `tables`**: `PostT`, and each of the six `Table`s of the result the Model's
    (`Model.tablesRust`): its `Vec<E>` of the padding's length holding the padding's limbs, its `Flushes` holding the
    flushes. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ∀ i, i < 6 →
    (vecLen m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (80 * i))).toNat =
        (Model.tablesRust.getD i default).padding.length ∧
      EListAt m' (vecPtr m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (80 * i)))
        ((Model.tablesRust.getD i default).padding.map Model.limbs) ∧
      FlushesIn env m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (80 * i + 24))
        (Model.tablesRust.getD i default).flushes

/-- **The functional total contract of `tables`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostF env) SretVecOut

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

/-- **A copy into the buffer and its tag with values**: `mstep`, and every `Table`'s values kept, the copied one's
    moved into the buffer. -/
theorem mstepF {m M M1 : MachineState} {top ret B D S E V : Word} {regs R : Reg → Word} {c : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hc : c < 6) (hG : GF env top ret regs m B 4 M) (hT4 : TB env B M (top + 18446744073709550968#64))
    (hT4V : TV env B M (top + 18446744073709550968#64) (padOf 4) (flOf 4))
    (hBT : BTF env B M c) (hS : TB env B M S) (hSV : TV env B M S (padOf c) (flOf c))
    (hSf : top.toNat ≤ S.toNat + 928 ∧ S.toNat + 72 ≤ top.toNat) (hS8 : S.toNat % 8 = 0)
    (hf : env.Frame (top + 18446744073709550688#64) (CopyOut R M) M M1) (r10 : R .x10 = D) (r12 : R .x12 = 72#64)
    (hcp : ∀ k, k < (72#64 : Word).toNat → M1.getByte (D + BitVec.ofNat 64 k) = M.getByte (S + BitVec.ofNat 64 k))
    (hcode : M1.code = M.code) (hst : env.Static M1)
    (hD : D = B + BitVec.ofNat 64 (80 * c)) (hE : E = B + BitVec.ofNat 64 (80 * c + 72))
    (hV : V = BitVec.ofNat 64 c) :
    GF env top ret regs m B 4 (M1.setMem E V) ∧ TB env B (M1.setMem E V) (top + 18446744073709550968#64) ∧
      TV env B (M1.setMem E V) (top + 18446744073709550968#64) (padOf 4) (flOf 4) ∧
      BTF env B (M1.setMem E V) (c + 1) := by
  obtain ⟨G1, T1, B1⟩ := mstep hW hlim h16 hc hG.1 hT4 hBT.1 hS hSf hS8 hf r10 r12 hcp hcode hst hD hE hV
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨hM, hB1, hB2, hB3, -, -⟩ := id hG.1
  have hx := hM.1.2.1
  have hmM := hM.next_le
  have q648 := top_sub (top := top) (c := 18446744073709550968#64) (k := 648) rfl (by omega)
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
  have eB : ∀ j, j < 480 → (B + BitVec.ofNat 64 j).toNat = B.toNat + j := fun j hj => toNat_add_ofNat (by omega)
  have eD : D.toNat = B.toNat + 80 * c := by rw [hD, eB _ (by omega)]
  have eE : E.toNat = B.toNat + 80 * c + 72 := by rw [hE, eB _ (by omega)]; omega
  have ho : ∀ a, CopyOut R M a → D.toNat ≤ a.toNat ∧ a.toNat < D.toNat + 72 := fun a ha => by
    unfold CopyOut at ha; rw [r10, r12] at ha
    exact Hash.KeccakFT.dwords_bounds ha (by omega)
  have hn1 := hf.1
  have hx1 := hf.2.1
  have kB : ∀ x : Word, (top.toNat ≤ x.toNat + 928 ∨ x.toNat < (env.next M).toNat ∧
      (x.toNat < D.toNat ∨ D.toNat + 72 ≤ x.toNat)) → M1.getMem x = M.getMem x := fun x hx' => by
    rcases hx' with h | ⟨h, h'⟩
    · exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at h; omega)
        fun hc' => by have := ho x hc'; omega
    · exact fkeep hf (.inl (by omega)) (.inl h) (fun e => by rw [e] at h; omega)
        fun hc' => by have := ho x hc'; omega
  have hn2 : env.next (M1.setMem E V) = env.next M1 := Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  have kE : ∀ x : Word, x.toNat ≠ E.toNat → (M1.setMem E V).getMem x = M1.getMem x := fun x h => get_ne h
  have hn : (env.next M).toNat ≤ (env.next (M1.setMem E V)).toNat := by rw [hn2]; exact hn1
  have kk : ∀ x : Word, (top.toNat ≤ x.toNat + 928 ∨ x.toNat < (env.next M).toNat ∧
      (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat)) → (M1.setMem E V).getMem x = M.getMem x := fun x hx' => by
    rw [kE x (by omega), kB x (by omega)]
  have kv : ∀ {T : Word} {pad : List (Word × Word)} {fl : LeanVM.Protocol.Verifier.Flushes},
      TV env B M T pad fl → top.toNat ≤ T.toNat + 928 → T.toNat + 72 ≤ top.toNat →
      TV env B (M1.setMem E V) T pad fl := fun hT l1 l2 =>
    hT.keep hn (by omega) (fun b _ _ => kk b (.inl (by omega))) (fun x l1 l2 => kk x (.inr ⟨l1, l2⟩))
  have hD8 : D.toNat % 8 = 0 := by omega
  have hTD : TV env B M1 D (padOf c) (flOf c) := hSV.move hn1 (fun w hw => SumFlatT.cp_word (n := 72) (w := w) hD8 hS8
    (by omega) (by omega) (by omega) fun k hk => hcp k (by rw [show (72#64 : Word).toNat = 72 from rfl]; exact hk))
    fun x l1 l2 => kB x (.inr ⟨l1, by omega⟩)
  refine ⟨⟨G1, kv hG.2.1 (by omega) (by omega), fun j hj => ?_⟩, T1, kv hT4V (by omega) (by omega),
    B1, fun i hi => ?_⟩
  · have := tw_nat (top := top) (by omega : j < 4) (by omega)
    exact kv (hG.2.2 j hj) (by omega) (by omega)
  · have e1 := eB (80 * i) (by omega)
    have kk' : ∀ x : Word, x.toNat < (env.next M1).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
        (M1.setMem E V).getMem x = M1.getMem x := fun x _ l2 => kE x (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (hBT.2 i hi).keep hn (by omega) (fun b l1 l2 => by rw [kE b (by omega), kB b (.inr ⟨by omega, by omega⟩)])
        fun x l1 l2 => kk x (.inr ⟨l1, l2⟩)
    · rw [← hD]
      exact hTD.keep (by rw [hn2]) (by omega) (fun b l1 l2 => kE b (by omega)) kk'

/-- **The return with values**: the six `Table`s of the buffer at their values, the header at `sret`. -/
theorem fin_okF {m M : MachineState} {top ret B : Word} {regs : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hG : G env top ret regs m B 4 M) (hBT : BTF env B M 6) :
    (∀ r', PostF env regs m r' (hdr M (regs .x10) B)) ∧ env.Frame top (SretVecOut regs m) m (hdr M (regs .x10) B) ∧
      env.Static (hdr M (regs .x10) B) := by
  obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 hG hBT.1
  refine ⟨fun r' => ⟨hPo r', fun i hi => ?_⟩, hFr, hSt⟩
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨hM, hB1, hB2, hB3, -, -⟩ := hG
  have hx := hM.1.2.1
  have hmM := hM.next_le
  set d := regs .x10 with hd
  have a8 : (d + 8#64).toNat = d.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 24 ≤ x.toNat) → (hdr M d B).getMem x = M.getMem x :=
    fun x hx' => by unfold hdr; repeat rw [get_ne (by omega)]
  have hn : env.next (hdr M d B) = env.next M := gM _ (.inl (by omega))
  have r8 : (hdr M d B).getMem (d + 8#64) = B := by
    unfold hdr; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  have e1 : (B + BitVec.ofNat 64 (80 * i)).toNat = B.toNat + 80 * i := toNat_add_ofNat (by omega)
  have hT := (hBT.2 i hi).keep (M' := hdr M d B) (by rw [hn]) (by omega) (fun b l1 l2 => gM b (.inl (by omega)))
    fun x l1 _ => gM x (.inl (by omega))
  obtain ⟨hl, hE, hF⟩ := hT.get
  rw [vecPtr_eq, r8]
  rw [show B + BitVec.ofNat 64 (80 * i) + 24#64 = B + BitVec.ofNat 64 (80 * i + 24) by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]] at hF
  refine ⟨by rw [hl, padOf, List.length_map], hE, hF⟩

end Rv64mc.Proof.Layout.TablesT
