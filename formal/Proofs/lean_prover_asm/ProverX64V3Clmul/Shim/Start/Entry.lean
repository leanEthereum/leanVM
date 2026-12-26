module

public import ProverX64V3Clmul.Shim.Start.Step
public import ProverX64V3Clmul.Shim.Start.EntryCuts

/-!
# `start`'s entry

`entry_at`: the caller's state at `start`'s address is at the cut `entry` (`Shim/Start/Cuts.lean`)
with `SBase` (no block owned yet): its regions (the frame, `res`, the input, the output, `free`'s
GOT slot, the empty table) data memory, not wrapping, the writable ones (the frame, `res`, the
output) apart from every other (`entry_wf`); none of them outer memory (`entry_out`); the GOT
slot's and the empty table's words (`entry_words`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End

@[expose] public section

/-- **Two ranges apart**: no byte of the second in the first, both nonempty and not wrapping. -/
theorem apart_of_bytes {b b' : BitVec 64} {n n' : Nat} (hnw : NoWrap b n) (_hnw' : NoWrap b' n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n', ¬ InRange b n (b' + BitVec.ofNat 64 i)) :
    Apart b n b' n' := by
  unfold Apart
  unfold NoWrap at hnw
  by_contra hc
  by_cases hle : b.toNat ≤ b'.toNat
  · apply h 0 hn'
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h (b.toNat - b'.toNat) (by omega)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := Or.symm h

section
variable [Host] {c : SC}

/-- The entry's ghosts. -/
abbrev gE (c : SC) : Nat → BitVec 64 := entryG c.m0 fsz labs

/-- The empty table's address. -/
abbrev tableA : BitVec 64 := (Kraken.label! emptyTableLabel).toBitVec

theorem entry_regions :
    entry.regions (gE c) = [(c.base, fsz + 8), (c.res, 296), (c.inp, 192), (c.outp, 32),
      (gotAddr "free", 8), (tableA, 32)] := rfl

/-- The frame lies in the entry's stack. -/
theorem frame_scratch (h : SHyp c) {a : BitVec 64} (ha : InRange c.base (fsz + 8) a) :
    scratchRet c.m0 (c.S + fsz) a := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  rw [← stack_scratch h, inRange_iff (by omega), hl]
  rw [inRange_iff (by omega)] at ha
  omega

/-- A range none of whose bytes is in the entry's stack is apart from the frame. -/
theorem apart_frame_of (h : SHyp c) {b : BitVec 64} {n : Nat} (hnw : NoWrap b n) (hn : 0 < n)
    (hs : ∀ i < n, ¬ scratchRet c.m0 (c.S + fsz) (b + BitVec.ofNat 64 i)) :
    Apart c.base (fsz + 8) b n := by
  have := h.rsp
  have hb := SC.base_toNat h
  exact apart_of_bytes (by unfold NoWrap; omega) hnw (by decide) hn
    fun i hi hin ↦ hs i hi (frame_scratch h hin)

theorem nw_res (h : SHyp c) : NoWrap c.res 296 := (h.objs (c.res, 296) (by simp [SC.res])).2.1

theorem nw_outp (h : SHyp c) : NoWrap c.outp 32 :=
  (h.objs (c.outp, 32) (by simp [SC.outp])).2.1

theorem nw_inp (h : SHyp c) : NoWrap c.inp 192 := by
  have := h.input.2.1.1
  unfold NoWrap
  simp only [List.length_append, List.length_cons, List.length_nil, publicInputWords,
    limbWords] at this
  omega

theorem nw_got (h : SHyp c) : NoWrap (gotAddr "free") 8 :=
  (h.rtpre.2.2.2.2.1.1 "free" (by decide)).2.1

theorem table_mem : (tableA, 32) ∈ staticRegions := by simp [staticRegions, startRo]

theorem nw_table (h : SHyp c) : NoWrap tableA 32 := by
  obtain ⟨-, gb, -, hr, -⟩ := h.statics
  exact (hr _ (List.mem_append_left _ table_mem)).1

/-- The table's bytes: off the stack and the objects. -/
theorem table_apart (h : SHyp c) {i : Nat} (hi : i < 32) :
    ¬ scratchRet c.m0 (c.S + fsz) (tableA + BitVec.ofNat 64 i) ∧
      ¬ InRange c.res 296 (tableA + BitVec.ofNat 64 i) ∧
      ¬ InRange c.outp 32 (tableA + BitVec.ofNat 64 i) := by
  obtain ⟨-, gb, -, hr, -⟩ := h.statics
  obtain ⟨-, -, hb⟩ := hr _ (List.mem_append_left _ table_mem)
  obtain ⟨hs, ho⟩ := hb i hi
  refine ⟨hs, ho (c.res, 296) List.mem_cons_self,
    ho (c.outp, 32) (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The input's bytes: in `R`, so off the stack, `res` and the output. -/
theorem inp_apart (h : SHyp c) {i : Nat} (hi : i < 192) :
    ¬ scratchRet c.m0 (c.S + fsz) (c.inp + BitVec.ofNat 64 i) ∧
      ¬ InRange c.res 296 (c.inp + BitVec.ofNat 64 i) ∧
      ¬ InRange c.outp 32 (c.inp + BitVec.ofNat 64 i) :=
  let ⟨_, hs, hr, ho⟩ := h.areas _ (inp_R h hi).1
  ⟨hs, hr, ho⟩

/-- **The entry's regions**: not wrapping, data memory, the writable ones apart from the others. -/
theorem entry_wf (h : SHyp c) : (entry.envAt c.k (gE c) c.m0).WFRo := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hnwF : NoWrap c.base (fsz + 8) := by unfold NoWrap; omega
  have hgR := h.got.1
  have hgO := h.got.2
  have hRO : Apart c.res 296 c.outp 32 := h.pre.2.2.2.2.2.1
  have hFR : Apart c.base (fsz + 8) c.res 296 :=
    apart_frame_of h (nw_res h) (by decide) fun i hi ↦
      ((h.objs (c.res, 296) (by simp [SC.res])).2.2 i hi).2
  have hFO : Apart c.base (fsz + 8) c.outp 32 :=
    apart_frame_of h (nw_outp h) (by decide) fun i hi ↦
      ((h.objs (c.outp, 32) (by simp [SC.outp])).2.2 i hi).2
  have hFI : Apart c.base (fsz + 8) c.inp 192 :=
    apart_frame_of h (nw_inp h) (by decide) fun i hi ↦ (inp_apart h hi).1
  have hFG : Apart c.base (fsz + 8) (gotAddr "free") 8 :=
    apart_frame_of h (nw_got h) (by decide) fun i hi hs ↦
      h.rtpre.2.2.2.2.2 "free" (by decide) i hi hs
  have hFT : Apart c.base (fsz + 8) tableA 32 :=
    apart_frame_of h (nw_table h) (by decide) fun i hi ↦ (table_apart h hi).1
  have hRI : Apart c.res 296 c.inp 192 :=
    apart_of_bytes (nw_res h) (nw_inp h) (by decide) (by decide) fun i hi ↦ (inp_apart h hi).2.1
  have hRG : Apart c.res 296 (gotAddr "free") 8 :=
    apart_of_bytes (nw_res h) (nw_got h) (by decide) (by decide) fun i hi ↦
      hgR "free" (by decide) i hi
  have hRT : Apart c.res 296 tableA 32 :=
    apart_of_bytes (nw_res h) (nw_table h) (by decide) (by decide) fun i hi ↦
      (table_apart h hi).2.1
  have hOI : Apart c.outp 32 c.inp 192 :=
    apart_of_bytes (nw_outp h) (nw_inp h) (by decide) (by decide) fun i hi ↦ (inp_apart h hi).2.2
  have hOG : Apart c.outp 32 (gotAddr "free") 8 :=
    apart_of_bytes (nw_outp h) (nw_got h) (by decide) (by decide) fun i hi ↦
      hgO "free" (by decide) i hi
  have hOT : Apart c.outp 32 tableA 32 :=
    apart_of_bytes (nw_outp h) (nw_table h) (by decide) (by decide) fun i hi ↦
      (table_apart h hi).2.2
  have hE : (entry.envAt c.k (gE c) c.m0).regions = entry.regions (gE c) := rfl
  have hreg : ∀ r b n, (entry.envAt c.k (gE c) c.m0).regions[r]? = some (b, n) →
      r < 6 ∧ (entry.regions (gE c))[r]?.getD (0, 0) = (b, n) := fun r b n hr ↦ by
    rw [hE] at hr
    refine ⟨?_, by rw [hr]; rfl⟩
    rw [entry_regions] at hr
    by_contra h6
    rw [List.getElem?_eq_none (by simp; omega)] at hr
    cases hr
  refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩
  · obtain ⟨h6, he⟩ := hreg r b n hr
    rw [entry_regions] at he
    interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
    · exact hnwF
    · exact nw_res h
    · exact nw_inp h
    · exact nw_outp h
    · exact nw_got h
    · exact nw_table h
  · obtain ⟨h6, he⟩ := hreg r b n hr
    rw [entry_regions] at he
    show (c.m0.dmem.get? _).isSome
    interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
    · exact (held_frame h hi).1
    · exact (held_res h hi).1
    · exact (held_inp h hi).1
    · exact (held_outp h hi).1
    · exact (held_got h hi).1
    · exact (held_table h hi).1
  · obtain ⟨h6, he1⟩ := hreg r b n hr
    obtain ⟨h6', he2⟩ := hreg r' b' n' hr'
    have hro' : r ∉ [2, 4, 5] := hro
    rw [entry_regions] at he1 he2
    show Apart b n b' n'
    interval_cases r <;> interval_cases r' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Prod.mk.injEq] at he1 he2 <;> obtain ⟨rfl, rfl⟩ := he1 <;> obtain ⟨rfl, rfl⟩ := he2 <;>
      first
      | exact absurd rfl hne
      | exact hFR | exact hFI | exact hFO | exact hFG | exact hFT
      | exact apart_symm hFR | exact hRI | exact hRO | exact hRG | exact hRT
      | exact apart_symm hFO | exact apart_symm hRO | exact hOI | exact hOG | exact hOT
      | simp at hro'

/-- The entry's regions miss the outer memory. -/
theorem entry_out (h : SHyp c) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.regions (gE c))[r]? = some (b, n) →
      ∀ i < n, ¬ c.Out (b + BitVec.ofNat 64 i) := by
  intro r b n hr i hi hout
  rw [entry_regions] at hr
  have h6 : r < 6 := by
    by_contra h6
    rw [List.getElem?_eq_none (by simp; omega)] at hr
    cases hr
  have hheld : c.Held (b + BitVec.ofNat 64 i) := by
    interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl⟩ := hr
    · exact held_frame h hi
    · exact held_res h hi
    · exact held_inp h hi
    · exact held_outp h hi
    · exact held_got h hi
    · exact held_table h hi
  rcases hout with h1 | h1 | h1
  · exact hheld.2.1 h1
  · exact hheld.2.2.1 h1
  · exact hheld.2.2.2 h1

/-- A word's bytes from `WordAt`. -/
theorem get?_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (hw : WordAt d a 8 v)
    {i : Nat} (hi : i < 8) : d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hw.1 i hi)
    rw [hy]
    rfl
  have heq : word d a = BitVec.ofNat 64 v := by
    unfold word
    rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
      ← LibcWitness.wordOf_eq_ofBytes, hw.2]
  rw [← heq]
  exact get?_of_word hw.1 hi

/-- **The label regions' words at the entry**: `free`'s GOT slot, the empty table. -/
theorem entry_words (h : SHyp c) :
    ∀ w ∈ gotWords 3 gotSyms ++ tableW, ∀ i < w.n,
      c.m0.dmem.get? ((entry.envAt c.k (gE c) c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt c.k (gE c) c.m0)) i) := by
  have hE : (entry.envAt c.k (gE c) c.m0).regions = entry.regions (gE c) := rfl
  have hb4 : (entry.envAt c.k (gE c) c.m0).base 4 = gotAddr "free" :=
    Env.base_eq (n := 8) (by rw [hE, entry_regions]; rfl)
  have hb5 : (entry.envAt c.k (gE c) c.m0).base 5 = tableA :=
    Env.base_eq (n := 32) (by rw [hE, entry_regions]; rfl)
  obtain ⟨hc, -⟩ := h.statics
  obtain ⟨hw, hz, -, -⟩ := StaticsContent.emptyTable hc
  intro w hw' i hi
  simp only [gotWords, gotSyms, tableW, List.mapIdx_cons, List.mapIdx_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl
  · rw [hb4, Nat.zero_add]
    have := get?_of_wordAt (h.rtpre.2.2.2.2.1.1 "free" (by decide)).1 hi
    rw [this]
    simp [Sym.eval]
  · rw [hb5, Nat.zero_add, get?_of_wordAt hw hi]
    simp [Sym.eval]
  all_goals
    rw [hb5]
    simp only at hi ⊢
  · have := hz i (by simp; omega)
    rw [addr_add] at this
    rw [this, List.getElem_replicate]
    simp [Sym.eval, byteOf]
  · have := hz (8 + i) (by simp; omega)
    rw [addr_add] at this
    rw [show 16 + i = 8 + (8 + i) by omega, this, List.getElem_replicate]
    simp [Sym.eval, byteOf]
  · have := hz (16 + i) (by simp; omega)
    rw [addr_add] at this
    rw [show 24 + i = 8 + (16 + i) by omega, this, List.getElem_replicate]
    simp [Sym.eval, byteOf]

/-- **The initial `SBase`**: at the entry, the runtime at `σ₀`, nothing owned. -/
theorem sbase_entry (h : SHyp c) : SBase c [] c.m0 := by
  refine ⟨h.pre.2.1, ⟨c.σ₀, ⟨h.rtpre.2.1, h.rtpre.2.2.1, h.rtpre.2.2.2.2.1, fun a ha ↦ .inl ha⟩,
    ⟨List.nodup_nil, fun b hb ↦ (List.not_mem_nil hb).elim⟩, ⟨fun b hb ↦ hb, fun b hb ↦ .inl hb⟩, rfl, rfl⟩,
    fun _ _ _ ↦ rfl⟩

/-- **The entry**: the caller's state at `start`'s address is at `entry` with `SBase`. -/
theorem entry_at (h : SHyp c) :
    AtS c entry (fun _ d ↦ SBase c [] d) (gE c) ⟨c.m0, Host.addrOf c.k⟩ :=
  (At2.entry2 (entry_wf h) (entry_words h) (entry_out h) (sbase_entry h)).toRel

end

end

end ProverX64V3Clmul.Shim.Start
