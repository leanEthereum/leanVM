module

public import ProverAsm.Bus.X64.Balance.Decompose.WalkBlocks
public import ProverAsm.Bus.X64.Balance.Decompose.Facts
public import ProverAsm.Bus.X64.Balance.Forms.Reg
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Runtime.Fragment

/-!
# `prove_balance`'s sides loop: the owners as a region

The head's walk (`cD s`, 4805) is its label, an edge to `cO s` (4806) that writes nothing (`w_cD_ok`). `cO s` adds
the `owners` array (`[Vec<Option<(usize, usize)>>; 3]`, 72 bytes at the sixth stack argument, ghost 28) as region
7, read-only. Its bytes are inputs (`owners_inputs`): data memory at the entry and kept since, apart from the frame
and the result (`inputs_apart_frame`, `inputs_apart_res`). `cO_step`: from `cD s` to `cO s`, `PDec s` kept.

The owners' 72 bytes do not wrap (`owners_nowrap`, `OwnersAt`'s), and no input is outer memory (`input_not_out`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.LayoutTables (and15_toNat)
open ProverAsm.Runtime.Fragment (apart_of_disjoint)

@[expose] public section

/-- The owners' address, stack argument 6. -/
abbrev ownersAt (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (stackArg m0 6)

theorem cO_rs (s : Nat) : (cO s).rs = c0.rs ++ [(28, 72)] := rfl
theorem cO_ro (s : Nat) : (cO s).ro = c0.ro ++ [7] := rfl
theorem cO_born (s : Nat) : (cO s).born = [] := rfl
theorem cO_bounds (s : Nat) : (cO s).bounds = alignD := rfl
theorem cO_aliases (s : Nat) : (cO s).aliases = [(.var 28, 7, 0)] := rfl
theorem cD_dirty (s : Nat) : (cD s).dirty = (cO s).dirty := rfl

/-- Regions 2 to 6, the GOT slots, are read-only. -/
theorem c0_ro_got : ∀ r < 7, 2 ≤ r → r ∈ c0.ro := by decide

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **Bytes every memory that agrees on the inputs holds a `usize` at are inputs.** -/
theorem inputs_of_usize {x : BitVec 64}
    (hU : ∀ d : DataMem, (∀ p, a.inputs p → d.get? p = m0.dmem.get? p) → ∃ v, UsizeAt d x v) {i : Nat}
    (hi : i < 8) : a.inputs (x + BitVec.ofNat 64 i) := by
  refine Classical.byContradiction fun hn => ?_
  let q := x + BitVec.ofNat 64 i
  obtain ⟨v, hv⟩ := hU (m0.dmem.erase q) fun p hp => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl
  have hb := bytes_of_usizeAt hv i hi
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at hb
  cases hb

/-- **The owners' 72 bytes are inputs**: the words of their three `Vec`s, which `BalancePre` gives in every memory
that agrees on the inputs. -/
theorem owners_inputs (h : BalancePre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < 72) :
    a.inputs (ownersAt m0 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcl, -⟩ := h
  have e : ∀ x y, off (off (ownersAt m0) x) y = off (ownersAt m0) (x + y) := fun x y => by
    rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hi8 := e (8 * (i / 8)) (i % 8)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at hi8
  rw [show ownersAt m0 + BitVec.ofNat 64 i = off (ownersAt m0) i from rfl, ← hi8]
  refine inputs_of_usize (m0 := m0) (fun d hd => ?_) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨-, -, hv⟩, -⟩ := hcl d hd
  obtain ⟨p, ⟨cap, h0, h8, h16, -⟩, -⟩ := hv (i / 24) (by omega)
  rw [e] at h8 h16
  rcases (by omega : i % 24 < 8 ∨ 8 ≤ i % 24 ∧ i % 24 < 16 ∨ 16 ≤ i % 24) with hc | hc | hc
  · exact ⟨_, by rw [show 8 * (i / 8) = 24 * (i / 24) by omega]; exact h0⟩
  · exact ⟨_, by rw [show 8 * (i / 8) = 24 * (i / 24) + 8 by omega]; exact h8⟩
  · exact ⟨_, by rw [show 8 * (i / 8) = 24 * (i / 24) + 16 by omega]; exact h16⟩

/-- **The owners' 72 bytes do not wrap.** -/
theorem owners_nowrap (h : BalancePre rt S σ0 T pool wp cell sc a m0) : NoWrap (ownersAt m0) 72 :=
  h.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1.1

/-- An input byte is none of the stack arguments' or the result's. -/
theorem input_regions (h : BalancePre rt S σ0 T pool wp cell sc a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬InRegions (balanceArgs m0 ++ (reg m0 .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))) p :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp).1

omit [Kraken.Labels] in
/-- A byte in a range is one of its. -/
theorem range_byte {x p : BitVec 64} {n : Nat} (hp : InRange x n p) : ∃ i < n, p = x + BitVec.ofNat 64 i :=
  ⟨(p - x).toNat, hp, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- **Inputs are apart from the frame**: the frame is the stack below the entry's RSP, its return address and the
stack arguments, none of which is an input. -/
theorem inputs_apart_frame (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {x : BitVec 64} {n : Nat}
    (hn : 0 < n) (hnw : NoWrap x n) (hin : ∀ i < n, a.inputs (x + BitVec.ofNat 64 i)) :
    Apart x n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) := by
  obtain ⟨hS0, h72⟩ := stack_facts h
  have hlo : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hloS : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have h8 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine apart_of_disjoint hn (by decide) hnw (by unfold NoWrap; rw [hlo]; omega) fun p hp hf => ?_
  obtain ⟨i, hi, rfl⟩ := range_byte hp
  have hreg := input_regions h (hin i hi)
  have hsc := (input_facts h (hin i hi)).2.1
  rw [inRange_iff (by rw [hlo]; omega), hlo] at hf
  by_cases hlt : (x + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8
  · refine hsc ?_
    unfold scratchRet
    rw [inRange_iff (by rw [hloS]; omega), hloS]
    omega
  · refine hreg ⟨(off (rspOf m0) 8, 64), List.mem_append_left _ List.mem_cons_self, ?_⟩
    rw [inRange_iff (by rw [h8]; omega), h8]
    omega

/-- **Inputs are apart from the result**, whose bytes no input is. -/
theorem inputs_apart_res (h : BalancePre rt S σ0 T pool wp cell sc a m0) {x : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap x n) (hin : ∀ i < n, a.inputs (x + BitVec.ofNat 64 i)) : Apart x n (reg m0 .rdi) 120 := by
  obtain ⟨-, -, -, -, -, hreg⟩ := pre_frame h
  obtain ⟨⟨hnwR, -⟩, -, -⟩ := res_facts hreg
  refine apart_of_disjoint hn (by decide) hnw hnwR fun p hp hr => ?_
  obtain ⟨i, hi, rfl⟩ := range_byte hp
  exact input_regions h (hin i hi) ⟨(reg m0 .rdi, 120), List.mem_append_right _ List.mem_cons_self, hr⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The owners' region is new at the edge to `cO s`** (`Fresh2` from 7): data memory (an input, kept), not
wrapping, apart from the frame and the result (the other regions, the GOT slots, are read-only, as it), not outer
memory. -/
theorem cO_fresh (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz) (h5 : g 5 = reg m0 .rdi) (h28 : g 28 = ownersAt m0)
    {d : MachineData} (hin : InputsKept a m0 d.dmem) : Fresh2 m0 d (Out σ0 S pool wp T sc a m0) (cO s) g 7 := by
  intro r hr b n hb
  have hb' := hb
  rw [Cut.regions_get, cO_rs, c0_rs] at hb'
  have h7 : r = 7 := by
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · omega
    · rw [List.getElem?_eq_none (by simp; omega)] at hb'
      cases hb'
  subst h7
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [h28]
  refine ⟨fun i hi => ?_, owners_nowrap h, fun r2 b2 n2 hne hb2 hro => ?_,
    fun _ i hi => input_not_out h (owners_inputs h hi),
    fun hb7 => by rw [cO_born] at hb7; cases hb7⟩
  · rw [hin _ (owners_inputs h hi)]
    exact (input_facts h (owners_inputs h hi)).2.2
  · have hro2 : r2 ∉ (cO s).ro := hro.resolve_left (by rw [cO_ro]; decide)
    rw [Cut.regions_get, cO_rs, c0_rs] at hb2
    rcases Nat.lt_or_ge r2 2 with h2 | h2
    · obtain rfl | rfl : r2 = 0 ∨ r2 = 1 := by omega
      · simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [h17]
        exact inputs_apart_frame h hS (by decide) (owners_nowrap h) fun i hi => owners_inputs h hi
      · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [h5]
        exact inputs_apart_res h (by decide) (owners_nowrap h) fun i hi => owners_inputs h hi
    · rcases Nat.lt_or_ge r2 7 with h7 | h7
      · exact absurd (by rw [cO_ro]; exact List.mem_append_left _ (c0_ro_got r2 h7 h2)) hro2
      · rcases Nat.lt_or_ge r2 8 with h8 | h8
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hb2
          cases hb2

/-- **The frame's slots `alignD` are 16-aligned**: the entry's RSP is `8` modulo `16`. -/
theorem alignD_ok (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {c : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (h0 : (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)) :
    ∀ q ∈ alignD, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨hS0, h72⟩ := stack_facts h
  have h16 : (rspOf m0).toNat % 16 = 8 := h.2.1
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  intro q hq
  simp only [alignD, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int))
    (BitVec.ofNat 64 15)).toNat < 1
  have ho' : o ≤ 2384 ∧ o % 16 = 0 := by
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [and15_toNat, Env.base_eq h0, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
  omega

/-- **From the sides loop's head to `cO s`**: the label, then the owners as region 7; the facts kept. -/
theorem cO_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cD s) (PDec rt S σ0 m0 a s) g st) {Sy : SState}
    (hm : Match ((cD s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cO s).i))
    (hok : cDChk s Sy = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st' := by
  simp only [cDChk, Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨he, hcv⟩, hmem⟩ := hok
  have hP := hA.p
  have h17 := base17 hA
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have h0 : ∀ {d : MachineData}, ((cO s).envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) :=
    fun {d} => by
      show ((cO s).regions g)[0]? = _
      rw [Cut.regions_get, cO_rs, c0_rs, ← h17]
      rfl
  have h7 : ((cO s).envAt k g st'.data).regions[7]? = some (g 28, 72) := by
    show ((cO s).regions g)[7]? = _
    rw [Cut.regions_get, cO_rs, c0_rs]
    rfl
  refine hA.next (σ := []) (p := 7) (lim := []) hm hpc he
    (cO_fresh h hS h17 h5 (args_ofNat h hP.2.2.1 (k := 5) (by decide)) (by rw [hdm]; exact hP.2.1)) (fun q hq => ?_) (fun q hq => ?_)
    (fun x hx => ?_) (hP.same hdm hm.df)
  · rw [cO_aliases, List.mem_singleton] at hq
    subst hq
    show g 28 = ((cO s).envAt k g st'.data).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq h7, BitVec.ofInt_ofNat, BitVec.add_zero]
  · rw [cO_bounds] at hq
    exact alignD_ok h hS h0 q hq
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

/-- **From the sides loop's head at side `s` to `cO s`**, its walk. -/
theorem cO_step (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cD s) (PDec rt S σ0 m0 a s) g st) :
    Eventually (step1 Host.exe)
      (fun st' => At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st') st := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cD0 ⟨trivial, trivial⟩ ?_
    refine ⟨fun st' hl => ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (cO_edge h hS hA hm hpc w_cD0_ok)
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cD1 ⟨trivial, trivial⟩ ?_
    refine ⟨fun st' hl => ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (cO_edge h hS hA hm hpc w_cD1_ok)
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cD2 ⟨trivial, trivial⟩ ?_
    refine ⟨fun st' hl => ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (cO_edge h hS hA hm hpc w_cD2_ok)

end

end

end ProverAsm.Bus.X64.Balance.Decompose
