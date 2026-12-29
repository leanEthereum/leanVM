module

public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Byte1
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Byte2
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Byte3
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Byte4
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Walks
public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Cuts

/-!
# `core::str::from_utf8` meets `StartK.FromUtf8Spec`

`from_utf8(out, ptr, len)` validates the `len` bytes at `ptr` as `core::str::run_utf8_validation`
does and writes `Ok(&str)` (the word `0`, `ptr`, `len`) or `Err(Utf8Error)` (the word `1`, the
error's fields) at `out`. It calls nothing and has no panic.

The proof: the entry (`entry_step`) to `.LBB86_4` or, with no byte, to the valid end; the loop
(`loop_spec`, `Step.lean`, `Walks.lean`, `Byte1.lean` to `Byte4.lean`), each cut's step lowering the
measure `μ` and keeping **the invariant `Inv (ba bs) i`** (`Model.lean`: the bytes before `i` checked
as core's `validateUTF8` checks them), to an end with core's `validateUTF8` `true` or `false`; the
ends (`end_step`) write the result and return. `String.fromUTF8?`'s answer is `validateUTF8`'s
(`fromUTF8?_isSome`).
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (out)
open ProverX64V3Clmul.Isa.ConvertsFromUtf8 (code)
open ProverX64V3Clmul.Shim.Callees (wordAt_leaf)
open ProverAsm.Model.End (fieldOf)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wOk := run code (jumpTable code) cuts ok.i ok.S
sym_walk wErr := run code (jumpTable code) cuts err.i err.S

theorem entry_edges : (leavesOf (run code (jumpTable code) cuts entry.i entry.S)).all
    (edgeChk entry) = true := by rw [wEntry]; decide +kernel

theorem entry_rax : wEntry.S1.reg .rax = some (.lit 0) := by decide +kernel

/-- The ends' writes: `out`'s 24 bytes. -/
abbrev limO : List (Nat × Nat × Nat) := [(1, 0, 24)]

theorem ok_exit : exitOk fsz ok.toCut wOk.S0 (.var 16) limO = true := by decide +kernel

theorem err_exit : exitOk fsz err.toCut wErr.S0 (.var 16) limO = true := by decide +kernel

theorem ok_w0 : ∀ t < 8, findWrite 1 (0 + t) wOk.S0.mem = some (.lit 0, t) := by decide +kernel
theorem ok_w8 : ∀ t < 8, findWrite 1 (8 + t) wOk.S0.mem = some (.var Reg64.rsi.idx, t) := by
  decide +kernel
theorem ok_w16 : ∀ t < 8, findWrite 1 (16 + t) wOk.S0.mem = some (.var Reg64.rdx.idx, t) := by
  decide +kernel
theorem err_w0 : ∀ t < 8, findWrite 1 (0 + t) wErr.S0.mem = some (.lit 1, t) := by decide +kernel

theorem ok_ret : run code (jumpTable code) cuts ok.i ok.S = some [⟨[], wOk.S0, .ret (.var 16)⟩] :=
  wOk

theorem err_ret : run code (jumpTable code) cuts err.i err.S =
    some [⟨[], wErr.S0, .ret (.var 16)⟩] :=
  wErr

/-! ## The entry -/

theorem cz_eval [Kraken.Labels] {env : Env} {n : Nat} (h3 : env.vars 3 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval env = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h3, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  · rintro rfl; rfl

theorem sub_toNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h x.isLt)
  rw [toNat_sub_of_le x _ (by rw [hn]; exact h), hn]

theorem field_eq {d : DataMem} {a : BitVec 64} {o : Nat} {v : Nat} (h : WordAt d (a + BitVec.ofNat 64 o) 8 v)
    (ho : o = 8 * (o / 8)) : fieldOf d a (o / 8) = v := by
  unfold fieldOf
  rw [← ho]
  exact h.2

theorem rcx_eval [Kraken.Labels] {env : Env} {n : Nat} (h3 : env.vars 3 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) :
    (Sym.ite (.not (.cmp .ult .W64 (.var 3) (.lit 15))) (.bin .sub .W64 (.var 3) (.lit 15))
      (.lit 0)).eval env = BitVec.ofNat 64 (n - 15) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h3]
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  by_cases h : n < 15
  · simp only [show (n < 15 % 2 ^ 64) = (n < 15) from rfl, h, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [show n - 15 = 0 by omega]
  · simp only [show (n < 15 % 2 ^ 64) = (n < 15) from rfl, h, decide_false, Bool.not_false,
      ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hn64 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rw [sub_toNat (by rw [hn64]; omega), hn64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le n 15) hn)]

section
variable [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData}

/-- The entry's environment is well formed: the frame and the table data memory, apart. -/
theorem entry_wf (hpre : StartK.FromUtf8Pre S bs m0) :
    (entry.envAt k (entryG m0 fsz [(utf8WidthLabel, 256)]) m0).WFRo := by
  obtain ⟨-, ⟨hS0, hS1, hSm⟩, hS, -, -, -, -, -, -, -, -, ht⟩ := hpre
  obtain ⟨⟨htb, -⟩, htm, htnw, hta⟩ := ht _ (List.mem_singleton_self _)
  dsimp only at htm htnw hta htb
  have hlen : utf8WidthBytes.length = 256 := width_len
  rw [hlen] at htm htnw hta
  unfold NoWrap at htnw
  unfold Apart stackOf at hta
  have hsS := sub_toNat (x := rspOf m0) hS0
  have hs24 := sub_toNat (x := rspOf m0) (n := 24) (by omega)
  rw [hsS] at hta
  have hg17 : entryG m0 fsz [(utf8WidthLabel, 256)] 17 = rspOf m0 - BitVec.ofNat 64 24 := by
    simp [entryG, fixedG]
  have hg18 : entryG m0 fsz [(utf8WidthLabel, 256)] 18 = (Kraken.label! utf8WidthLabel).toBitVec := by
    simp [entryG]
  have hreg : (entry.envAt k (entryG m0 fsz [(utf8WidthLabel, 256)]) m0).regions =
      [(rspOf m0 - BitVec.ofNat 64 24, 32), ((Kraken.label! utf8WidthLabel).toBitVec, 256)] := by
    show entry.regions _ = _
    simp [entry, Cut2.entry, Cut.entry, Cut.regions, hg17, hg18]
  refine Env.wf_of_ro ?_ ?_
  · rw [hreg]
    refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ⟨htm, htnw⟩, trivial⟩
    · have := hSm (S - 24 + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 24 + i) =
          rspOf m0 - BitVec.ofNat 64 24 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [hsS]; generalize (2 : Nat) ^ 64 = M at *; omega),
          toNat_add_ofNat _ _ (by rw [hs24]; generalize (2 : Nat) ^ 64 = M at *; omega), hsS, hs24]
        omega] at this
    · unfold NoWrap; rw [hs24]; generalize (2 : Nat) ^ 64 = M at *; omega
  · intro r r' b b' n n' hr hne hb hb'
    rw [hreg] at hb hb'
    have hr0 : r = 0 := by
      match r, hb with
      | 0, _ => rfl
      | 1, _ => exact absurd (show (1 : Nat) ∈ [1] from List.mem_singleton_self _) hr
      | j + 2, hb => simp at hb
    subst hr0
    match r', hb' with
    | 0, _ => exact absurd rfl hne
    | 1, hb' =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      rw [hs24]
      omega
    | j + 2, hb' => simp at hb'

/-- **The entry**: no byte, the valid end; else `.LBB86_4` at `0`, a window of `min n 4`. -/
theorem entry_step (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0) :
    Eventually (step1 Host.exe) (fun st ↦ Q k bs m0 st ∨
      ∃ j g, At2 k m0 24 NoOut NoH (node j) (fact bs m0 j) g st) ⟨m0, Host.addrOf k⟩ := by
  have hlt := hpre.2.2.2.2.2.2.2.2.1
  have hlt64 : bs.length < 2 ^ 64 := Nat.lt_trans hlt (by decide)
  have hsz : (ba bs).size = bs.length := size_ba bs
  have hA : At2 k m0 24 NoOut NoH entry (fun _ _ ↦ True) (entryG m0 fsz [(utf8WidthLabel, 256)])
      ⟨m0, Host.addrOf k⟩ :=
    At2.entry2 (entry_wf hpre) (fun w hw ↦ by cases hw) (fun _ _ _ _ _ _ h ↦ h) trivial
  have h3 : entryG m0 fsz [(utf8WidthLabel, 256)] 3 = BitVec.ofNat 64 bs.length := by
    have h := hA.fixed.regs .rdx
    rw [show Reg64.rdx.idx = 3 from rfl] at h
    rw [h, hpre.2.2.2.2.2.2.2.1]
    exact g_ofNat _
  have h19 : entryG m0 fsz [(utf8WidthLabel, 256)] 19 = 0#64 := by
    simp [entryG, fixedG, allRegs, List.find?, Reg64.idx]
  have hfr : Fr m0 (⟨m0, Host.addrOf k⟩ : MachineState).data := SameOutside.refl _ _
  have hE := entry_edges
  rw [wEntry] at hE
  simp only [leavesOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, edgeChk] at hE
  obtain ⟨hE0, hE1, hE2, hE3, hE4⟩ := hE
  refine At2.walk hp hA wEntry ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No byte: valid.
    have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval
        (entry.envAt k (entryG m0 fsz [(utf8WidthLabel, 256)]) m0) = true := hc.1
    rw [cz_eval h3 hlt64, decide_eq_true_eq] at hc0
    obtain ⟨g', h⟩ := to_fin hpre hA (dirty0 rfl) rfl hm hpc hE0 hpre.1 hfr (v := true)
      (inv_end (by rw [hsz, hc0]; exact inv_zero _))
    exact .done _ (.inl (.inl ⟨g', h⟩))
  · -- Bytes: `.LBB86_4` at `0`.
    have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval
        (entry.envAt k (entryG m0 fsz [(utf8WidthLabel, 256)]) m0) = false := hc.1
    rw [cz_eval h3 hlt64, decide_eq_false_iff_not] at hc0
    have hrax : ((wEntry.S1.reg .rax).getD (.lit 0)).eval
        (entry.envAt k (entryG m0 fsz [(utf8WidthLabel, 256)]) m0) =
        entryG m0 fsz [(utf8WidthLabel, 256)] 19 + BitVec.ofNat 64 0 := by
      rw [entry_rax, h19]; rfl
    have hrcx : ((wEntry.S1.reg .rcx).getD (.lit 0)).eval
        (entry.envAt k (entryG m0 fsz [(utf8WidthLabel, 256)]) m0) =
        BitVec.ofNat 64 (bs.length - 15) := by
      have : wEntry.S1.reg .rcx = some (.ite (.not (.cmp .ult .W64 (.var 3) (.lit 15)))
          (.bin .sub .W64 (.var 3) (.lit 15)) (.lit 0)) := by decide +kernel
      rw [this]
      exact rcx_eval h3 hlt64
    have go : ∀ K, 1 ≤ K → K ≤ 4 → (K = 4 ∨ K = bs.length) → K ≤ bs.length →
        edgeOk2 (σOf wEntry.S1) entry (byte K) 2 wEntry.S1 lim = true →
        Eventually (step1 Host.exe) (fun st ↦ Q k bs m0 st ∨
          ∃ j g, At2 k m0 24 NoOut NoH (node j) (fact bs m0 j) g st) st' := by
      intro K hK1 hK4 hKe hKn he
      obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty0 rfl) rfl hm hpc he (c := 0)
        (by rw [hrax, h19]; rfl) (fun _ ↦ by rw [h19]; simpa using hKn)
        (F := ByteP K bs m0) fun g' h19' h22' h20' ↦
          ⟨⟨⟨hm.df.trans hpre.1, fr_next hpre hA rfl hfr hm (wr_of_edge he),
            by rw [h19', h19]; simp,
            by rw [h19', h19]; exact inv_zero _, h20'.trans hrcx⟩,
            by rw [h19', h19]; simpa using hKn, h22'⟩, by omega, hK4,
            by rw [h19', h19]; simpa using hKe⟩
      exact .done _ (.inr ⟨.byte K, g', hA'⟩)
    obtain ⟨K, hK⟩ : ∃ K, K = min bs.length 4 := ⟨_, rfl⟩
    have hK1 : 1 ≤ K := by omega
    have hK4 : K ≤ 4 := by omega
    interval_cases K
    · exact go 1 (by decide) (by decide) (by omega) (by omega) hE1
    · exact go 2 (by decide) (by decide) (by omega) (by omega) hE2
    · exact go 3 (by decide) (by decide) (by omega) (by omega) hE3
    · exact go 4 (by decide) (by decide) (by omega) (by omega) hE4

/-! ## The loop -/

/-- **A node's step.** -/
theorem node_step (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0) (j : Nd) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 24 NoOut NoH (node j) (fact bs m0 j) g st) :
    Eventually (step1 Host.exe) (Next k bs m0 (μ bs j g)) st := by
  cases j with
  | head => exact head_step hp hpre hA
  | blk => exact blk_step hp hpre hA
  | blkRd => exact blkRd_step hp hpre hA
  | asc => exact asc_step hp hpre hA
  | byte K =>
    have hK : 0 < K ∧ K ≤ 4 := ⟨hA.p.2.1, hA.p.2.2.1⟩
    obtain ⟨hK0, hK4⟩ := hK
    interval_cases K
    · exact byte1_step hp hpre hA
    · exact byte2_step hp hpre hA
    · exact byte3_step hp hpre hA
    · exact byte4_step hp hpre hA

/-- **The loop**: from any node, an end. -/
theorem loop_spec (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0) {j : Nd}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 24 NoOut NoH (node j) (fact bs m0 j) g st) :
    Eventually (step1 Host.exe) (Q k bs m0) st :=
  loop (fun n st ↦ ∃ j g, n = μ bs j g ∧ At2 k m0 24 NoOut NoH (node j) (fact bs m0 j) g st)
    (fun _ _ ⟨j, _, hn, h⟩ ↦ Eventually.mono (node_step hp hpre j h) fun _ h' ↦
      h'.imp id fun ⟨j', g', h2, hlt⟩ ↦ ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, hA⟩

/-! ## The ends -/

/-- **An end** writes the result and returns: `StartK.FromUtf8Post`. -/
theorem end_step (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0) {st : MachineState}
    (hQ : Q k bs m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      StartK.FromUtf8Post S bs m0 st'.data) st := by
  have hpre' := hpre
  obtain ⟨-, ⟨hS0, hS1, hSm⟩, hS, hom, honw, hoap, -⟩ := hpre'
  have hs24 := sub_toNat (x := rspOf m0) (n := 24) (by omega)
  have hsS := sub_toNat (x := rspOf m0) hS0
  -- What both ends share: the frame and `out` the only bytes changed, both data memory.
  have post : ∀ {c : Cut2} {v : Bool} {g : Nat → BitVec 64} {st' : MachineState} {L : SState},
      c.rs = [(17, 32), (Reg64.rdi.idx, 24)] →
      At2 k m0 24 NoOut NoH c (EndP v bs m0) g st → Match (c.envAt k g st.data) L st'.data →
      writesWithin L limO = true →
      Saved m0 st'.data → st'.data.df = false → (fieldOf st'.data.dmem (out m0) 0 = 0 ↔ v = true) →
      (fieldOf st'.data.dmem (out m0) 0 = 0 →
        fieldOf st'.data.dmem (out m0) 1 = (reg m0 .rsi).toNat ∧
          fieldOf st'.data.dmem (out m0) 2 = bs.length) →
      StartK.FromUtf8Post S bs m0 st'.data := by
    intro c v g st' L hrs hA hm hw hsv hdf h0 h12
    obtain ⟨-, hfr, hv⟩ := hA.p
    have hb1 : (c.envAt k g st.data).regions[1]? = some (out m0, 24) := by
      show (c.regions g)[1]? = _
      rw [Cut.regions_get, hrs]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
      rw [hA.fixed.regs .rdi]
    have hso : SameOutside m0.dmem st'.data.dmem
        (fun a ↦ InRange (out m0) 24 a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) S a) := by
      refine (hfr.trans (hm.sameOutside_within hA.wf hw)).mono fun a h ↦ ?_
      rcases h with h | ⟨q, hq, b, sz, hb, h1, h2⟩
      · refine .inr ?_
        unfold NoWrap at honw
        rw [inRange_iff (by rw [hs24]; generalize (2 : Nat) ^ 64 = M at *; omega), hs24] at h
        rw [inRange_iff (by rw [hsS]; generalize (2 : Nat) ^ 64 = M at *; omega), hsS]
        omega
      · simp only [limO, List.mem_singleton] at hq
        subst hq
        rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold NoWrap at honw
        exact .inl ((inRange_iff honw).mpr ⟨by simpa using h1, by simpa using h2⟩)
    have hmap : ∀ a, (InRange (out m0) 24 a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) S a) →
        (m0.dmem.get? a).isSome := by
      intro a h
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' honw h
        exact hom i hi
      · have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 S) S := by
          unfold NoWrap; rw [hsS]; omega
        obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' hnw h
        exact hSm i (by omega)
    refine ⟨hsv, hdf, hso, HoleKept.of_sameOutside hso hmap, ?_, h12⟩
    rw [fromUTF8?_isSome, hv]
    exact h0
  rcases hQ with ⟨g, hA⟩ | ⟨g, hA⟩
  · -- Valid: `Ok(&str)`.
    refine At2.walk hp hA ok_ret ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc ok_exit
    have hb1 : (ok.envAt k g st.data).regions[1]? = some (out m0, 24) := by
      show (ok.regions g)[1]? = _
      rw [Cut.regions_get]
      simp only [fin, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
      rw [hA.fixed.regs .rdi]
    have hw0 := wordAt_leaf hm hb1 (off := 0) (by decide) ok_w0
    have hw8 := wordAt_leaf hm hb1 (off := 8) (by decide) ok_w8
    have hw16 := wordAt_leaf hm hb1 (off := 16) (by decide) ok_w16
    have f0 : fieldOf st'.data.dmem (out m0) 0 = 0 := field_eq (o := 0) hw0 rfl
    have f1 : fieldOf st'.data.dmem (out m0) 1 = (reg m0 .rsi).toNat := by
      rw [field_eq (o := 8) hw8 rfl]
      show (g Reg64.rsi.idx).toNat = _
      rw [hA.fixed.regs .rsi]
    have f2 : fieldOf st'.data.dmem (out m0) 2 = bs.length := by
      rw [field_eq (o := 16) hw16 rfl]
      show (g Reg64.rdx.idx).toNat = _
      rw [hA.fixed.regs .rdx, hpre.2.2.2.2.2.2.2.1]
    have hwr : writesWithin wOk.S0 limO = true := by decide +kernel
    refine .done _ ⟨e1, e2, post rfl hA hm hwr e3 (hm.df.trans hA.p.1) ⟨fun _ ↦ rfl, fun _ ↦ f0⟩
      fun _ ↦ ⟨f1, f2⟩⟩
  · -- Invalid: `Err`.
    refine At2.walk hp hA err_ret ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc err_exit
    have hb1 : (err.envAt k g st.data).regions[1]? = some (out m0, 24) := by
      show (err.regions g)[1]? = _
      rw [Cut.regions_get]
      simp only [fin, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
      rw [hA.fixed.regs .rdi]
    have hw0 := wordAt_leaf hm hb1 (off := 0) (by decide) err_w0
    have f0 : fieldOf st'.data.dmem (out m0) 0 = 1 := field_eq (o := 0) hw0 rfl
    have hwr : writesWithin wErr.S0 limO = true := by decide +kernel
    have hv := hA.p.2.2
    refine .done _ ⟨e1, e2, post rfl hA hm hwr e3 (hm.df.trans hA.p.1)
      ⟨fun h ↦ (by rw [f0] at h; cases h), fun h ↦ (by cases h)⟩ fun h ↦ (by rw [f0] at h; cases h)⟩

end

/-- **`core::str::from_utf8` meets `StartK.FromUtf8Spec`**, placed at `k`. -/
theorem fromUtf8_spec [Host] {k S : Nat} (hp : Placed code k) : StartK.FromUtf8Spec S := by
  intro bs m0 hpre
  rw [show Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel = Host.addrOf k
    from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hpre) fun st h ↦ ?_
  rcases h with h | ⟨j, g, h⟩
  · exact end_step hp hpre h
  · exact Eventually.bind (loop_spec hp hpre h) fun st' h' ↦ end_step hp hpre h'

#guard_axioms fromUtf8_spec

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
