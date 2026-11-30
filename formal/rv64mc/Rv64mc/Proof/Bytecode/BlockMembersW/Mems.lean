/-
  Rv64mc.Proof.Bytecode.BlockMembersW.Mems

  The members in memory as `block_members`' functional proof carries them (`MemsAt`): each member's word and count
  in the current memory, its positions read in `group_by_word`'s return memory `M1` (where `BlockMembersB.KeepPos`
  says they stay). One placing pass (`BlockMembersB.stepMem`) moves the model one `takeStep` (`memsAt_step`), and at
  the return, with the elements' positions' buffers placed as `BlockMembersB.PE` says, `MemsAt` gives
  `GroupByWordW.MembersF` of the final memory (`membersF_of`, `ret_members`).

  ## Main definitions

  * `MemsAt`

  ## Main results

  * `MemsAt.keep`, `membersF_of`, `ret_members`, `stepMem_q8`, `memsAt_step`, `wordsAt_step`
-/

import Rv64mc.Proof.Bytecode.BlockMembersW.Model

namespace Rv64mc.Proof.Bytecode.BlockMembersW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.GroupByWordB (ptrG lenG)
open Rv64mc.Proof.Bytecode.BlockMembersB (PE PEs KeepPos InPos half_keep stepMem stepMem_rd stepMem_vals)

/-- **The members `gs` at `B`** in `M`: each one's word and count in `M`, its positions read in `M1`. -/
def MemsAt (M1 M : MachineState) (B : Word) (gs : List (Word × List (BitVec 16))) : Prop :=
  ∀ j (h : j < gs.length), M.getMem (B + BitVec.ofNat 64 (32 * j)) = gs[j].1 ∧ lenG M B j = gs[j].2.length ∧
    ∀ t (ht : t < gs[j].2.length), M1.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = gs[j].2[t]

theorem MemsAt.nil {M1 M : MachineState} {B : Word} : MemsAt M1 M B [] := fun _ h => absurd h (Nat.not_lt_zero _)

/-- `MemsAt` kept by a memory that keeps the members' `32 n` bytes. -/
theorem MemsAt.keep {M1 M X : MachineState} {B : Word} {gs : List (Word × List (BitVec 16))} (h : MemsAt M1 M B gs)
    (hB : B.toNat + 32 * gs.length < 2 ^ 64)
    (hk : ∀ b : Word, B.toNat ≤ b.toNat → b.toNat < B.toNat + 32 * gs.length → X.getMem b = M.getMem b) :
    MemsAt M1 X B gs := fun j hj => by
  have e : (B + BitVec.ofNat 64 (32 * j)).toNat = B.toNat + 32 * j := toNat_add_ofNat (by omega)
  have e16 : (B + BitVec.ofNat 64 (32 * j) + 16#64).toNat = B.toNat + 32 * j + 16 := by
    rw [toNat_add_ofNat (by omega), e]
  have e24 : (B + BitVec.ofNat 64 (32 * j) + 24#64).toNat = B.toNat + 32 * j + 24 := by
    rw [toNat_add_ofNat (by omega), e]
  obtain ⟨h1, h2, h3⟩ := h j hj
  unfold lenG at h2 ⊢
  unfold ptrG at h3 ⊢
  rw [hk _ (by omega) (by omega), hk _ (by omega) (by omega), hk _ (by omega) (by omega)]
  exact ⟨h1, h2, h3⟩

/-- **`MemsAt` gives `MembersF`** where every element's positions are `PE`'s and kept since `M1`. -/
theorem membersF_of {env : Env} {m M1 X : MachineState} {L : Nat} {Bg G P : Word}
    {gs : List (Word × List (BitVec 16))} (hA : MemsAt M1 X P gs) (hpe : PEs env m M1 L Bg G X P gs.length)
    (hk : KeepPos env m M1 Bg G X) : GroupByWordW.MembersF X P gs := fun j hj => by
  obtain ⟨h1, h2, h3⟩ := hA j hj
  refine ⟨h1, h2, fun t ht => ?_⟩
  rw [← h3 t ht]
  obtain ⟨-, hP⟩ := hpe j hj
  unfold lenG at h2
  unfold ptrG
  rcases hP with ⟨h0, -⟩ | ⟨p1, p2, p3, -⟩
  · omega
  · exact half_keep hk p1 p2 p3 (by omega)

/-- **The return's members**: after the result's header `(C, B, n)` is stored in the caller's slot `s`, `MemsAt`
    of the result gives its `MembersF`. -/
theorem ret_members {env : Env} {m M1 M : MachineState} {L : Nat} {Bg G top s B C n : Word}
    {gs : List (Word × List (BitVec 16))} (hA : MemsAt M1 M B gs) (hn : n.toNat = gs.length)
    (hpe : PEs env m M1 L Bg G M B n.toNat) (hk : KeepPos env m M1 Bg G M)
    (hown : env.Owned m top s 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hM1 : (env.next M1).toNat ≤ (env.next M).toNat)
    (hnC : n.toNat ≤ C.toNat) (hfr : C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) :
    GroupByWordW.MembersF (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) B gs := by
  have hlay := env.layout
  have s24 := hown.2
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hsep : ∀ a : Word, (env.next m).toNat ≤ a.toNat + 7 → a.toNat < env.heapEnd.toNat →
      MachineState.getMem (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) a = M.getMem a :=
    fun a h1 h2 => by
      have hsep : s.toNat + 24 ≤ a.toNat + 7 ∨ a.toNat + 8 ≤ s.toNat := by rcases hown.1 with h | h <;> omega
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · exact fun j hj => absurd hj (by omega)
  obtain ⟨hf1, hf2⟩ := hfr.resolve_left (by omega)
  rw [hn] at hpe
  refine membersF_of (hA.keep (by omega) fun b h1 h2 => hsep b (by omega) (by omega))
    (hpe.keep (fun b hb => by unfold InRange at hb; exact hsep b (by omega) (by omega)) (by omega))
    (hk.trans fun w hw => hsep w hw.2.1 (by have := hw.2.2.1; omega))

/-- The pass's store at `q - 8`: the member's word. -/
theorem stepMem_q8 {M : MachineState} {e q : Word} (hq8 : 8 ≤ q.toNat)
    (hq : q.toNat + 24 < 2 ^ 64) : (stepMem M e q).getMem (q + 18446744073709551608#64) = M.getMem e := by
  have qm : (q + 18446744073709551608#64).toNat = q.toNat - 8 := toNat_neg rfl (by omega)
  have q8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  simp only [stepMem]
  rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-- **One pass on the model**: member `x` of `a.2` (at `e`) copied to the result's element `a.1.length` (at `q - 8`)
    and emptied, as `takeStep a x`. -/
theorem memsAt_step {M1 M : MachineState} {B P e q : Word} {N x : Nat}
    {a : List (Word × List (BitVec 16)) × List (Word × List (BitVec 16))}
    (hBP : B.toNat + 32 * N ≤ P.toNat) (hPn : P.toNat + 32 * N < 2 ^ 64) (h2 : a.2.length = N)
    (h1 : a.1.length < N) (hx : x < N) (he : e.toNat = B.toNat + 32 * x)
    (hq : q.toNat = P.toNat + 8 + 32 * a.1.length) (hA2 : MemsAt M1 M B a.2) (hA1 : MemsAt M1 M P a.1) :
    MemsAt M1 (stepMem M e q) B (takeStep a x).2 ∧ MemsAt M1 (stepMem M e q) P (takeStep a x).1 := by
  have ea : ∀ (Z : Word) (y o : Nat), Z.toNat + 32 * y + o < 2 ^ 64 →
      (Z + BitVec.ofNat 64 (32 * y) + BitVec.ofNat 64 o).toNat = Z.toNat + 32 * y + o := fun Z y o h => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have ez : ∀ (Z : Word) (y : Nat), Z.toNat + 32 * y < 2 ^ 64 →
      (Z + BitVec.ofNat 64 (32 * y)).toNat = Z.toNat + 32 * y := fun Z y h => toNat_add_ofNat h
  obtain ⟨v16, v24, w16, w24⟩ := stepMem_vals (M := M) (e := e) (q := q) (by omega) (by omega) (by omega)
    (by omega)
  have hgx : a.2.getD x (0, []) = a.2[x]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  obtain ⟨gx1, gx2, gx3⟩ := hA2 x (by omega)
  unfold lenG at gx2
  unfold ptrG at gx3
  have hex : B + BitVec.ofNat 64 (32 * x) = e := BitVec.eq_of_toNat_eq (by rw [ez B x (by omega)]; omega)
  rw [hex] at gx1 gx2 gx3
  have hts : takeStep a x = (a.1 ++ [a.2[x]'(by omega)], a.2.set x ((a.2[x]'(by omega)).1, [])) := by
    unfold takeStep; rw [hgx]
  rw [hts]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hy2 : y < N := by rw [List.length_set] at hy; omega
    unfold lenG ptrG
    have f0 := ez B y (by omega)
    have f16 := ea B y 16 (by omega)
    have f24 := ea B y 24 (by omega)
    by_cases hxy : y = x
    · subst hxy
      simp only [List.getElem_set_self, List.length_nil]
      rw [hex]
      refine ⟨by rw [stepMem_rd (by omega) (by omega) (by omega) (by omega) (by omega)]; exact gx1, ?_,
        fun t ht => absurd ht (Nat.not_lt_zero _)⟩
      rw [v24]; rfl
    · simp only [List.getElem_set_ne (fun h => hxy h.symm)]
      obtain ⟨g1, g2, g3⟩ := hA2 y (by omega)
      unfold lenG at g2
      unfold ptrG at g3
      have hxy' : 32 * y + 32 ≤ 32 * x ∨ 32 * x + 32 ≤ 32 * y := by omega
      rw [stepMem_rd (a := B + BitVec.ofNat 64 (32 * y)) (by omega) (by omega) (by omega) (by rw [f0]; omega)
          (by rw [f0]; omega),
        stepMem_rd (a := B + BitVec.ofNat 64 (32 * y) + 16#64) (by omega) (by omega) (by omega) (by rw [f16]; omega)
          (by rw [f16]; omega),
        stepMem_rd (a := B + BitVec.ofNat 64 (32 * y) + 24#64) (by omega) (by omega) (by omega) (by rw [f24]; omega)
          (by rw [f24]; omega)]
      exact ⟨g1, g2, g3⟩
  · have hy2 : y < a.1.length + 1 := by
      rw [List.length_append, List.length_singleton] at hy; omega
    unfold lenG ptrG
    have f0 := ez P y (by omega)
    have f16 := ea P y 16 (by omega)
    have f24 := ea P y 24 (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy2 with hy' | hyl
    · simp only [List.getElem_append_left hy']
      obtain ⟨g1, g2, g3⟩ := hA1 y hy'
      unfold lenG at g2
      unfold ptrG at g3
      rw [stepMem_rd (a := P + BitVec.ofNat 64 (32 * y)) (by omega) (by omega) (by omega) (by rw [f0]; omega)
          (by rw [f0]; omega),
        stepMem_rd (a := P + BitVec.ofNat 64 (32 * y) + 16#64) (by omega) (by omega) (by omega) (by rw [f16]; omega)
          (by rw [f16]; omega),
        stepMem_rd (a := P + BitVec.ofNat 64 (32 * y) + 24#64) (by omega) (by omega) (by omega) (by rw [f24]; omega)
          (by rw [f24]; omega)]
      exact ⟨g1, g2, g3⟩
    · simp only [hyl, List.getElem_concat_length]
      rw [hyl] at f0 f16 f24
      have h0 : P + BitVec.ofNat 64 (32 * a.1.length) = q + 18446744073709551608#64 :=
        BitVec.eq_of_toNat_eq (by rw [f0, toNat_neg (k := 8) rfl (by omega)]; omega)
      have h16 : P + BitVec.ofNat 64 (32 * a.1.length) + 16#64 = q + 8#64 :=
        BitVec.eq_of_toNat_eq (by rw [f16, toNat_add_ofNat (by omega)]; omega)
      have h24 : P + BitVec.ofNat 64 (32 * a.1.length) + 24#64 = q + 16#64 :=
        BitVec.eq_of_toNat_eq (by rw [f24, toNat_add_ofNat (by omega)]; omega)
      rw [h16, h24, h0, stepMem_q8 (by omega) (by omega), w16, w24]
      exact ⟨gx1, gx2, gx3⟩

/-- The sorted order's words kept by a pass. -/
theorem wordsAt_step {M : MachineState} {B O P e q : Word} {N : Nat} {ws : List Word} (h : WordsAt M O ws)
    (hl : ws.length = N) (hBO : B.toNat + 32 * N ≤ O.toNat) (hOP : O.toNat + 8 * N ≤ P.toNat)
    (hPn : P.toNat + 32 * N < 2 ^ 64) (he2 : e.toNat + 32 ≤ B.toNat + 32 * N)
    (hq1 : P.toNat + 8 ≤ q.toNat) (hq2 : q.toNat + 24 ≤ P.toNat + 32 * N) : WordsAt (stepMem M e q) O ws :=
  ⟨h.1, fun c hc => by
    have fo : (O + BitVec.ofNat 64 (8 * c)).toNat = O.toNat + 8 * c := toNat_add_ofNat (by omega)
    rw [stepMem_rd (by omega) (by omega) (by omega) (by rw [fo]; omega) (by rw [fo]; omega)]
    exact h.2 c hc⟩

end Rv64mc.Proof.Bytecode.BlockMembersW
