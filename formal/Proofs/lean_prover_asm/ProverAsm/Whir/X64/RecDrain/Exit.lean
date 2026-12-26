module

public import ProverAsm.Whir.X64.RecDrain.Loops
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.RecDrain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# The trampoline: the slot written back

From `ex` (`.LBB677_18`): the slot's tag and value stored, the callee-saved registers popped, the
return (`ex_step`). Memory is the claim's effect (`recDrainEff`: the slot holding the claim's sum)
but on the stack, the runtime's memory and where the entry had none.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Whir.X64.FoldRows (usize_leaf eAt_of_limbs E_toBytes_length EAt)
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

sym_walk wEx := run code (jumpTable code) cuts ex.i ex.S

/-! ## Memory with bytes put -/

theorem putFrom_out (d : DataMem) (a p : BitVec 64) (bs : List UInt8) (n : Nat)
    (h : ∀ i < bs.length, a + BitVec.ofNat 64 (n + i) ≠ p) :
    ((bs.zipIdx n).foldl (fun d q => d.insert (a + BitVec.ofNat 64 q.2) q.1) d).get? p = d.get? p := by
  induction bs generalizing d n with
  | nil => rfl
  | cons b bs ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih _ (n + 1) fun i hi => by
      rw [show n + 1 + i = n + (i + 1) by omega]; exact h (i + 1) (by simp; omega)]
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i hc
      exact absurd (by simpa using hc) (by simpa using h 0 (by simp))
    · rfl

theorem putFrom_in (d : DataMem) (a : BitVec 64) (bs : List UInt8) (n : Nat)
    (hn : n + bs.length ≤ 2 ^ 64) (i : Nat) (hi : i < bs.length) :
    ((bs.zipIdx n).foldl (fun d q => d.insert (a + BitVec.ofNat 64 q.2) q.1) d).get?
      (a + BitVec.ofNat 64 (n + i)) = some bs[i] := by
  induction bs generalizing d n i with
  | nil => simp at hi
  | cons b bs ih =>
    simp only [List.length_cons] at hn
    rw [List.zipIdx_cons, List.foldl_cons]
    cases i with
    | zero =>
      have hne : ∀ i' < bs.length, a + BitVec.ofNat 64 (n + 1 + i') ≠ a + BitVec.ofNat 64 (n + 0) :=
        fun i' hi' he => by
          have := congrArg BitVec.toNat (add_left_cancel he)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
          omega
      rw [putFrom_out _ _ _ bs (n + 1) hne, Std.ExtHashMap.get?_eq_getElem?,
        Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rename_i hc
        exact absurd (by simp) hc
    | succ i' =>
      rw [show n + (i' + 1) = n + 1 + i' by omega]
      exact ih _ (n + 1) (by omega) i' (by simpa using hi)

/-- Memory with `bs` put at `a`, at `a`'s bytes. -/
theorem put_in {d : DataMem} {a : BitVec 64} {bs : List UInt8} (hn : bs.length ≤ 2 ^ 64) {i : Nat}
    (hi : i < bs.length) : (putBytes d a bs).get? (a + BitVec.ofNat 64 i) = some bs[i] := by
  have := putFrom_in d a bs 0 (by omega) i hi
  rwa [Nat.zero_add] at this

/-- Memory with `bs` put at `a`, elsewhere. -/
theorem put_out {d : DataMem} {a p : BitVec 64} {bs : List UInt8}
    (h : ∀ i < bs.length, a + BitVec.ofNat 64 i ≠ p) : (putBytes d a bs).get? p = d.get? p :=
  putFrom_out d a p bs 0 fun i hi => by rw [Nat.zero_add]; exact h i hi

theorem optBytes_length (o : Option E) : (optBytes o).length = 32 := by
  cases o <;> simp [optBytes, LeanVM.Protocol.KeccakHash.wordBytes, E_toBytes_length]

/-- An `Option<F192>` holding `x`, from its tag word and its value. -/
theorem bytes_opt {d : DataMem} {a : BitVec 64} {x : E} (ht : UsizeAt d a 1) (hx : EAt d (a + 8#64) x) :
    BytesAt d a (optBytes (some x)) := by
  intro i hi
  rw [optBytes_length] at hi
  have hw : (LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64)).length = 8 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  by_cases h8 : i < 8
  · simp only [optBytes]
    rw [List.getElem_append_left (by rw [hw]; exact h8)]
    exact ht.2 i (by rw [show (1 : Nat).toUInt64 = (1 : UInt64) from rfl, hw]; exact h8)
  · simp only [optBytes]
    rw [List.getElem_append_right (by rw [hw]; omega)]
    have := hx (i - 8) (by rw [E_toBytes_length]; omega)
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      show 8 + (i - 8) = i by omega] at this
    simp only [hw]
    exact this

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-- **The slot written back and the return**: memory the claim's effect but on the stack, the
runtime's memory and where the entry had none. -/
theorem ex_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH ex (PX rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      SavedRel (rtRel σ0.own) m0 st'.data ∧ st'.data.df = false ∧ KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem ∧
      (∃ σ1, RtH rt σ0 m0 σ1 st'.data ∧ σ1.live = σ0.live) ∧
      SameOutside (recDrainEff P.base P.p P.eq c m0.dmem) st'.data.dmem
        (fun a => scratch m0 S a ∨ σ0.own a ∨ Unm m0 a)) st := by
  obtain ⟨⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩, x, hx, h72, h73, h74, h75⟩ := hA.p
  have hc : Std0 ex = true := by decide +kernel
  have h17 := base17 hA
  have h5 : g 5 = P.data := (hA.fixed.regs .rdi).trans hpre.1
  have h18 := base18 hA hc
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlt := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hwk := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnw9 := slot_noWrap (inv_slots hpre.2.2.2.2.2.2.1).1 hwk
  set E0 := ex.envAt k g st.data with hE0
  have hb9 : E0.regions[9]? = some (P.slot c.worker, 32) := by
    show (ex.regions g)[9]? = _; rw [regions_eq hc h17 h5 h18 hb (by decide)]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEx ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hpc', hrsp, hsv, hso⟩ := At2.exit hA hm hpc (lim := [(9, 0, 32)]) (by decide +kernel)
  -- the slot's bytes
  have u0 := usize_leaf (off := 0) (v := .var 72) hm hb9 (by decide) (by decide +kernel)
  have u8 := usize_leaf (off := 8) (v := .var 73) hm hb9 (by decide) (by decide +kernel)
  have u16 := usize_leaf (off := 16) (v := .var 74) hm hb9 (by decide) (by decide +kernel)
  have u24 := usize_leaf (off := 24) (v := .var 75) hm hb9 (by decide) (by decide +kernel)
  have hslot : BytesAt st'.data.dmem (P.slot c.worker) (optBytes (some x)) := by
    refine bytes_opt ?_ (eAt_of_limbs fun j => ?_)
    · have := u0
      rw [show (Sym.var 72).eval E0 = g 72 from rfl, h72, BitVec.add_zero] at this
      exact this
    · match j with
      | 0 => have := u8; rw [show (Sym.var 73).eval E0 = g 73 from rfl, h73] at this
             rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (8 * ((0 : Fin 3) : Nat)) =
               BitVec.ofNat 64 8 by decide]
             exact this
      | 1 => have := u16; rw [show (Sym.var 74).eval E0 = g 74 from rfl, h74] at this
             rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (8 * ((1 : Fin 3) : Nat)) =
               BitVec.ofNat 64 16 by decide]
             exact this
      | 2 => have := u24; rw [show (Sym.var 75).eval E0 = g 75 from rfl, h75] at this
             rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (8 * ((2 : Fin 3) : Nat)) =
               BitVec.ofNat 64 24 by decide]
             exact this
  refine .done _ ⟨hpc', hrsp, hsv, (df_leaf hm).trans hdf, hA.kept.trans (hm.kept_ro hA.wf),
    ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := [(9, 0, 32)]) (by decide +kernel) (by decide) hrt, hlive⟩,
    fun a ha => ?_⟩
  have heff : recDrainEff P.base P.p P.eq c m0.dmem =
      putBytes m0.dmem (P.slot c.worker) (optBytes (some x)) := by
    unfold recDrainEff
    simp only [hlt, ↓reduceIte]
    rw [← hx]
  rw [heff]
  by_cases hs : ∃ i < 32, a = P.slot c.worker + BitVec.ofNat 64 i
  · obtain ⟨i, hi, rfl⟩ := hs
    rw [put_in (by rw [optBytes_length]; omega) (by rw [optBytes_length]; exact hi)]
    exact hslot i (by rw [optBytes_length]; exact hi)
  · rw [put_out fun i hi he => hs ⟨i, by rw [optBytes_length] at hi; exact hi, he.symm⟩]
    refine hso a fun h => ha ?_
    rcases h with h | h | h | h
    · obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
      simp only [ex, dirt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl
      · change (ex.regions g)[0]? = some (b, sz) at hbq
        rw [regions_eq hc h17 h5 h18 hb (by decide)] at hbq
        simp only [regs0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
        refine .inl ?_
        unfold scratch
        simp only at h1 h2
        rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
        omega
      all_goals
        change (ex.regions g)[9]? = some (b, sz) at hbq
        rw [regions_eq hc h17 h5 h18 hb (by decide)] at hbq
        simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        simp only at h1 h2
        exact absurd (addr_of_range (b := P.slot c.worker) (n := 32) (by omega) (by omega)) hs
    · exact h.elim
    · rcases h with h | h
      · exact .inr (.inl h)
      · exact .inl (Nat.lt_of_lt_of_le h (Nat.sub_le S 112))
    · exact .inr (.inr h)

end

end

end ProverAsm.Whir.X64.RecDrain
