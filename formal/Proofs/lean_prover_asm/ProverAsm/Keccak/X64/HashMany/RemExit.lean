module

public import ProverAsm.Keccak.X64.HashMany.GroupNext
public meta import ProverAsm.Keccak.X64.HashMany.GroupNext
public import ProverAsm.Model.Keccak.Contract

/-!
# The remainder's head and the exit of `hash_many_from_state_uninit`

After the groups (`remC`, `.LBB203_7`) the code compares the digests `n = out.len() / 32` with
`n & !3`, those of the groups. When they are equal it returns (`_17`); else it computes the whole
blocks' bytes (RBX), the tail's (frame word `0`) and the first remaining input's pointer (R13, 128
past it) and enters the remainder's loop over the inputs one at a time (`_9`, `iC`).

- `remOut`: `out`'s bytes before input `i` of the remainder: every group's digests, then the
  scalar sponge's of the remainder's inputs before `i`;
- `remOut_eq`: before input `n`, `hashMany`'s bytes;
- `iC`, `IP`: the remainder's head, input `i` (ghost 70), its pointer plus 128 (ghost 71);
- `Done`: the return `HashManySpec` asks for;
- `exit_post`: a `ret` leaf, `out` holding `remOut m0 n`, is `Done`; `frame_cov` what a cut of the
  frame writes;
- `rem_spec`: from `remC`, `Done` or `iC`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- `out`'s bytes before input `i` of the remainder: every group's digests, then those of the
remainder's inputs before `i`, one at a time. -/
def remOut (m0 : MachineData) (i : Nat) : List UInt8 :=
  groupsOut m0 (outLenN m0 / 128) ++
    (List.range' (outLenN m0 / 128 * 4) (i - outLenN m0 / 128 * 4)).flatMap fun j =>
      hashFromState keccakF (input (dataB m0) (lenN m0) j) (stateK m0)

/-- **Before input `n`, `out` holds `hashMany`'s bytes.** -/
theorem remOut_eq {m0 : MachineData} (hd : (dataB m0).length = outLenN m0 / 32 * lenN m0) :
    remOut m0 (outLenN m0 / 32) =
      hashMany (dataB m0) (lenN m0) (stateK m0) (outLenN m0 / 32) := by
  rw [← Contract.hashMany_eq _ _ _ _ hd, hashManyFromStateUninit, hashManyWith, remOut, groupsOut,
    Nat.div_div_eq_div_mul]
  rfl

/-- **The remainder's head** (`.LBB203_9`), input `i` (R12, ghost 70) at R13 less 128 (ghost 71). -/
def iC : Cut2 where
  i := 1928
  rs := frameC.rs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, blkS), (.rsi, .var 4), (.r8, .var 3),
    (.r12, .var 70), (.r13, .var 71), (.r15, .ptr 9 1472)]
  words := remC.words ++ [⟨9, 0, 8, tailS⟩]
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro

/-- The first remaining input's ghosts, from `remC`. -/
def σi : List (Nat × Sym) :=
  [(70, .bin .and .W64 (.lit 288230376151711740) (.bin .shr .W64 (.var 9) (.lit 5))),
    (71, .bin .add .W64 (.lit 128) (.bin .add .W64 (.var 5)
      (.bin .mul .W64 (.bin .mul .W64 (.bin .shr .W64 (.var 9) (.lit 7)) (.var 3)) (.lit 4))))]

section
variable [Kraken.Labels]

/-- Input `i`'s ghosts: its index, its pointer plus 128. -/
def InAt (m0 : MachineData) (g : Nat → BitVec 64) (i : Nat) : Prop :=
  outLenN m0 / 128 * 4 ≤ i ∧ i < outLenN m0 / 32 ∧ g 70 = BitVec.ofNat 64 i ∧
    g 71 = reg m0 .rdi + BitVec.ofNat 64 (i * lenN m0 + 128)

/-- **At the remainder's head**: the aligned frame, input `i`, `out` the digests before it. -/
def IP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧ ∃ i, InAt m0 g i ∧ BytesAt d.dmem (reg m0 .r8) (remOut m0 i)

end

/-- The return `HashManySpec` asks for. -/
abbrev Done [Host] (S : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ HashManyPost S m0 st.data

/-! ## The arithmetic of the remainder's head -/

/-- Clearing the low 2 bits. -/
theorem and_m4 (x : BitVec 64) : (x &&& 18446744073709551612#64).toNat = x.toNat - x.toNat % 4 := by
  have h := and_split x 18446744073709551612#64 3#64 (by decide) (by decide)
  rw [BitVec.toNat_and x 3#64, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  omega

/-- The groups' digests: `n` below `2 ^ 58` cleared of its low 2 bits. -/
theorem mask_fc {y : BitVec 64} (hy : y.toNat < 2 ^ 58) :
    (288230376151711740#64 &&& y).toNat = 4 * (y.toNat / 4) := by
  have hlow : y &&& 288230376151711743#64 = y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (288230376151711743#64).toNat = 2 ^ 58 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
  rw [BitVec.and_comm, show 288230376151711740#64 = 288230376151711743#64 &&& 18446744073709551612#64
    by decide, ← BitVec.and_assoc, hlow, and_m4]
  omega

theorem shr_toNat (x : BitVec 64) (s : Nat) (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 s)).toNat = x.toNat / 2 ^ s := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hs, show x.ushiftRight s = x >>> s from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## The exit -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A byte of the 48 pushed bytes, the aligned frame or the outer memory is in the entry's stack. -/
theorem stack_of (hpre : HashManyPre S m0) {a : BitVec 64}
    (h : (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) :
    InRange (stackOf m0 (hashManyStack S)) (hashManyStack S) a := by
  obtain ⟨hnR, -, -, -⟩ := stack_nums hpre
  have hlt := (rspOf m0).isLt
  have hn64 : (BitVec.ofNat 64 (hashManyStack S)).toNat = hashManyStack S := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have e1 : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [toNat_sub_of_le _ _ (by rw [hn64]; exact hnR), hn64]
  have e2 : (a - (rspOf m0 - BitVec.ofNat 64 (hashManyStack S))).toNat =
      a.toNat - ((rspOf m0).toNat - hashManyStack S) := by
    rw [toNat_sub_of_le _ _ (by rw [e1]; omega), e1]
  unfold InRange stackOf
  rw [e2]
  omega

/-- **A `ret` leaf** is `Done` when `out` holds `remOut m0 n` and what the cut and the walk may have
written lies in the entry's stack or `out`. -/
theorem exit_post (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hdf : st.data.df = false) {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk 48 A.toCut S' (.var 16) lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat ∨ outH m0 g a)
    (hn : NoNew m0 st'.data) (hout : BytesAt st'.data.dmem (reg m0 .r8) (remOut m0 (outLenN m0 / 32))) :
    Done S m0 st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  have hd : (dataB m0).length = outLenN m0 / 32 * lenN m0 := by
    obtain ⟨-, -, -, -, -, hdl, -⟩ := hpre
    simp [dataB, NativeRustcX64.bytesOf, hdl, outLenN, lenN]
  refine ⟨h1, h2, ?_, ⟨?_, h3⟩, hm.df.trans hdf⟩
  · rw [remOut_eq hd] at hout
    exact hout
  refine SameOutside.drop_unm h4 (fun a h => ?_) hn
  rcases h with h | h | h | h
  · rcases hcov a h with h | h
    · exact .inl (.inr (stack_of hpre h))
    · exact .inl (.inl h)
  · exact .inl (.inl h)
  · rw [out_iff hnR] at h
    exact .inl (.inr (stack_of hpre ⟨by omega, by omega⟩))
  · exact .inr h

/-- What a cut of the frame and a walk writing in the aligned frame may have written: the entry's
stack. -/
theorem frame_cov (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hrs : A.rs = frameC.rs)
    (hdirty : A.dirty = [(0, 0, 48), (9, 0, 3136)]) (h40 : g 40 = alignedBase m0) (a : BitVec 64)
    (h : InLim (A.envAt k g st.data) (A.dirty ++ [(9, 0, 3136)]) a) :
    (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat ∨ outH m0 g a := by
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  have h17 : (g 17).toNat = (rspOf m0).toNat - 48 := by
    have := congrArg BitVec.toNat hA.fixed.base
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := (g 17).isLt
    have := (rspOf m0).isLt
    omega
  have hr0 : (A.envAt k g st.data).regions[0]? = some (g 17, 56) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hrs, frameC_rs]
    rfl
  have hr9 : (A.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (A.regions g)[9]? = _
    rw [Cut.regions_get, hrs, frameC_rs]
    simp [rsE, h40]
  obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
  refine .inl ?_
  rw [hdirty] at hq
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [hr0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at ha1 ha2
    omega
  all_goals
    rw [hr9] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at ha1 ha2
    omega

end

set_option maxHeartbeats 0 in
sym_walk wRem := run code (jumpTable code) [1928] remC.i remC.S

theorem rem_exit_ok : exitOk 48 remC.toCut wRem.S1 (.var 16) [(9, 0, 3136)] = true := by
  decide +kernel

theorem rem_i_ok : edgeOk2 σi remC iC 10 wRem.S0 [(9, 0, 3136)] = true := by decide +kernel

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the remainder's head**: the return when the digests are the groups', else input
`n & !3`. -/
theorem rem_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) remC (RemP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' => Done S m0 st' ∨
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) iC (IP m0) g' st' ∧ NoNew m0 st'.data) st := by
  obtain ⟨hdf, h40, hout⟩ := hA.p
  have hpre' := hpre
  obtain ⟨-, -, -, h32, h63, hdl, -⟩ := hpre'
  have hv : ∀ r : Reg64, g r.idx = m0.regs.get64 r := hA.fixed.regs
  have h9 : g 9 = reg m0 .r9 := hv .r9
  have hEv : (remC.envAt k g st.data).vars = g := rfl
  have hN : (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)).toNat = outLenN m0 / 32 := by
    rw [shr_toNat _ _ rfl, h9]; rfl
  have hM : (BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711740)
      (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5))).toNat = outLenN m0 / 128 * 4 := by
    have hy : (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)).toNat < 2 ^ 58 := by
      rw [hN]; unfold outLenN; have := (reg m0 .r9).isLt; omega
    have key := mask_fc hy
    rw [hN] at key
    rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711740)
        (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)) =
        288230376151711740#64 &&& BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5) by
      simp only [BinOp.apply, low_W64, ext_W64], key, Nat.div_div_eq_div_mul]
    omega
  have hr9 : (remC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (remC.regions g)[9]? = _
    rw [Cut.regions_get, show remC.rs = rsE ++ [(40, 3136)] from frameC_rs]
    simp [rsE, h40]
  have e128 : outLenN m0 / 128 = outLenN m0 / 32 / 4 := by rw [Nat.div_div_eq_div_mul]
  refine At2.walkR hR.lift hp hA (cut_in0 hpre hA rfl rfl (by decide) h40)
    wRem ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711740)
        (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)))
        (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)))) = true := hc.1
    simp only [CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc1
    have hlt : outLenN m0 / 128 * 4 < outLenN m0 / 32 := by
      have : outLenN m0 / 128 * 4 ≠ outLenN m0 / 32 := fun h => hc1 (BitVec.eq_of_toNat_eq
        (by rw [hM, hN, h]))
      omega
    have hreg : (iC.envAt k (gOf σi (remC.envAt k g st.data)) st'.data).regions =
        (remC.envAt k g st.data).regions := rfl
    have hG : (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 7)).toNat = outLenN m0 / 128 := by
      rw [shr_toNat _ _ rfl, h9]; rfl
    have h3 : (g 3).toNat = lenN m0 := by
      rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
    have hd4 : 4 * (outLenN m0 / 128 * lenN m0) < 2 ^ 64 := by
      have h1 : 4 * (outLenN m0 / 128) ≤ outLenN m0 / 32 := by omega
      have h2 : 4 * (outLenN m0 / 128) * lenN m0 ≤ outLenN m0 / 32 * lenN m0 :=
        Nat.mul_le_mul_right _ h1
      rw [← Nat.mul_assoc]
      have := (reg m0 .rsi).isLt
      unfold outLenN lenN at *
      omega
    have hso := hm.sameOutside_within hA.wf (show writesWithin wRem.S0 [(9, 0, 3136)] = true by
      have h := rem_i_ok
      simp only [edgeOk2, Bool.and_eq_true] at h
      exact h.1.1.2)
    refine .done _ (.inr ⟨_, hA.next (B := iC) hm hpc (σ := σi) (p := 10) (lim := [(9, 0, 3136)])
      rem_i_ok (fresh2_none (by decide)) (fun q hq => by cases hq) ?_ ?_ ?_,
      hn.of_match hA.wf rfl hm⟩)
    · intro q hq
      simp only [iC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact At2.bounds_align hA (by simp [remC, frameC]) hreg
    · rintro a (⟨q, hq, rest⟩ | h)
      · refine .inl ⟨q, ?_, rest⟩
        simp only [remC, iC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq ⊢
        rcases hq with rfl | rfl | rfl <;> simp
      · exact .inr h
    · refine ⟨hm.df.trans hdf, h40, outLenN m0 / 128 * 4, ⟨le_refl _, hlt, ?_, ?_⟩, ?_⟩
      · show BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711740)
          (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)) = _
        exact BitVec.eq_of_toNat_eq (by rw [hM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have := (reg m0 .r9).isLt; unfold outLenN; omega)])
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (BinOp.apply .add .W64 (g 5)
          (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
            (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 7)) (g 3)) (BitVec.ofNat 64 4))) = _
        have hx : BinOp.apply .mul .W64 (BinOp.apply .mul .W64
            (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 7)) (g 3)) (BitVec.ofNat 64 4) =
            BitVec.ofNat 64 (outLenN m0 / 128 * 4 * lenN m0) := by
          apply BitVec.eq_of_toNat_eq
          have hgl := hG
          simp only [BinOp.apply, low_W64, ext_W64] at hgl ⊢
          rw [BitVec.toNat_mul, BitVec.toNat_mul, hgl, h3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mul_right_comm (outLenN m0 / 128) 4]
          rw [Nat.mod_eq_of_lt (show outLenN m0 / 128 * lenN m0 < 2 ^ 64 by omega),
            show 4 % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt (show outLenN m0 / 128 * lenN m0 * 4 < 2 ^ 64 by
              omega)]
        simp only [BinOp.apply, low_W64, ext_W64] at hx ⊢
        rw [hx, show g 5 = m0.regs.get64 .rdi from hA.fixed.regs .rdi, BitVec.ofNat_add,
          BitVec.add_comm (BitVec.ofNat 64 128), BitVec.add_assoc]
      · have : remOut m0 (outLenN m0 / 128 * 4) = groupsOut m0 (outLenN m0 / 128) := by
          simp [remOut]
        rw [this]
        exact bytes_kept hso hout fun i hi => frame_not_out hpre hr9 (by
          rw [groupsOut_length] at hi; unfold outLenN at hi ⊢; omega)
  · rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711740)
        (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)))
        (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)))) = false := hc.1
    simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc1
    have heq : outLenN m0 / 128 * 4 = outLenN m0 / 32 := by
      rw [← hM, ← hN, hc1]
    have hso := hm.sameOutside_within hA.wf (show writesWithin wRem.S1 [(9, 0, 3136)] = true by
      decide +kernel)
    refine .done _ (.inl (exit_post hpre hA hdf hm hpc rem_exit_ok (frame_cov hpre hA rfl rfl h40)
      (hn.of_match hA.wf rfl hm) ?_))
    rw [← heq]
    have : remOut m0 (outLenN m0 / 128 * 4) = groupsOut m0 (outLenN m0 / 128) := by simp [remOut]
    rw [this]
    refine bytes_kept hso hout fun i hi => frame_not_out hpre hr9 (by
      rw [groupsOut_length] at hi; unfold outLenN at hi ⊢; omega)

end

end

end ProverAsm.Keccak.X64.HashMany
