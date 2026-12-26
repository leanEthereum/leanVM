module

public import ProverX64V3Clmul.DropGlue.Witness.Exec
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverAsm.Heavy

/-!
# `drop_glue::<Witness>` meets `WitnessDropSpec` (x86-64)

The drop frees, in order, the addresses `witnessFree` lists: each extent's `words` buffer, the
extents' buffer, then `padding`'s `words` buffer. The caller names the blocks `bl` at those
addresses, so the run's blocks given back are always a prefix of `bl`, `bl.take n` after the first
`n` addresses (`RowSet.take_next`). What the drop reads of the extents lies in their buffer
(`buf_blk`, from `VecOk`), which the drop frees after them.

The proof follows `drop_glue::<RowSet>`'s (`RowSet.Spec`) for one `Rows` with 40-byte elements, and
reuses its invariant (`RowSet.Inv`) and its generic lemmas: the extents' loop (`loop_spec`), its
head (`head_spec`), the extents' buffer (`outer_spec`), `padding` (`end_spec`), and
`witnessDrop_spec`.
-/

namespace ProverX64V3Clmul.DropGlue.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (tF lS nS Runs Same tz cz lRegs upToL upToL_succ upToL_prefix
  vecFree_zero vecFree_ne wordOf_lt8 take_next take_all not_mem_take tz_eval cz_eval bytes_of_wordAt
  kept_of_same match_l match_n lEnv nEnv)
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessWitness (entryLabel label_2 label_4 label_5 label_7 label_8)

/-! ## The addresses in the order the drop frees them -/

@[expose] public section

/-- Extent `i`, in the extents' buffer of the `Witness` at `a`. -/
abbrev extA (d : DataMem) (a : BitVec 64) (i : Nat) : BitVec 64 := ptrOf d a 1 + BitVec.ofNat 64 (40 * i)

/-- The `words` buffers of the first `i` extents of the `Witness` at `a`. -/
def wordsL (d : DataMem) (a : BitVec 64) (i : Nat) : List (BitVec 64) := upToL (fun i ↦ vecFree d (extA d a i)) i

/-- What the drop needs of the blocks `bl` it frees from the `Witness` at RDI: at `witnessFree`'s
addresses, none empty, the extents within their capacity, what it reads in them inside one. -/
structure BlOk [Kraken.Labels] (m0 : MachineData) (bl : List Blk) : Prop where
  addrs : bl.map (·.1) = witnessFree m0.dmem (reg m0 .rdi)
  ok : VecOk m0.dmem (reg m0 .rdi)
  pos : ∀ b ∈ bl, 0 < b.2
  reads : ∀ r ∈ witnessReads m0.dmem (reg m0 .rdi), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2

end

public section

theorem witnessFree_eq (d : DataMem) (a : BitVec 64) :
    witnessFree d a = wordsL d a (fieldOf d a 2) ++ vecFree d a ++ optVecFree d (a + 24#64) := rfl

theorem wordsL_succ (d : DataMem) (a : BitVec 64) (i : Nat) :
    wordsL d a (i + 1) = wordsL d a i ++ vecFree d (extA d a i) :=
  upToL_succ _ i

theorem optVecFree_none {d : DataMem} {a : BitVec 64} (h : fieldOf d a 0 = 0 ∨ 2 ^ 63 ≤ fieldOf d a 0) :
    optVecFree d a = [] := by
  unfold optVecFree
  split
  · rfl
  · next hn => exact absurd h hn

theorem optVecFree_some {d : DataMem} {a : BitVec 64} (h : ¬ (fieldOf d a 0 = 0 ∨ 2 ^ 63 ≤ fieldOf d a 0)) :
    optVecFree d a = [ptrOf d a 1] := by
  unfold optVecFree
  split
  · next hy => exact absurd hy h
  · rfl

/-- `padding`'s field `f`, a word of the `Witness`. -/
theorem fieldOf_pad (d : DataMem) (a : BitVec 64) (f : Nat) :
    fieldOf d (a + 24#64) f = wordOf d (a + BitVec.ofNat 64 (24 + 8 * f)) 8 := by
  rw [fieldOf, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_add_ofNat]

/-- **`VecOk` is satisfiable**: it holds of the empty `Witness` (every word `0`), here memory
reading `0` everywhere. -/
theorem vecOk_empty (a : BitVec 64) : VecOk (∅ : DataMem) a := by
  simp [VecOk, fieldOf, wordOf]

/-- `jle` after `cmpq $0` on `padding`'s capacity: its top bit set, or zero. -/
theorem le24_eval [Kraken.Labels] {env : Env} {w : Nat} (h : env.load 1 24 8 = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 64) : le24.eval env = decide (w = 0 ∨ 2 ^ 63 ≤ w) := by
  have e : le24.eval env = ((BitVec.ofNat 64 w).msb || BitVec.ofNat 64 w == 0#64) := by
    simp [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h, show (0#64).signed = 0 from rfl]
  rw [e, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  by_cases h0 : w = 0
  · subst h0
    decide
  · have hne : BitVec.ofNat 64 w ≠ 0#64 := fun e ↦ h0 (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this)
    simp [h0, hne]

theorem sl_len {a n : Nat} (h : a + n ≤ wCode.length) : (sl a n).length = n := by
  simp only [sl, List.length_take, List.length_drop]
  omega

theorem sl_in [Host] {k a n : Nat} (hp : Placed wCode k) (h : a + n ≤ wCode.length) (hn : 0 < n) :
    (sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sl a n).IsInfixAt wCode a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData} {bl : List Blk}

/-- The `Witness`'s region, the drop's one object. -/
abbrev wObj (m0 : MachineData) : List Blk := [(reg m0 .rdi, 40)]

/-- The environment of the `Witness`'s blocks: the frame, the `Witness` and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (reg m0 .rdi, 40), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- The extents' buffer. -/
abbrev xp (m0 : MachineData) : BitVec 64 := ptrOf m0.dmem (reg m0 .rdi) 1

/-- The number of extents. -/
abbrev xn (m0 : MachineData) : Nat := fieldOf m0.dmem (reg m0 .rdi) 2

/-- The number of blocks given back before extent `i`. -/
abbrev nAt (m0 : MachineData) (i : Nat) : Nat := (wordsL m0.dmem (reg m0 .rdi) i).length

/-- The number of blocks given back before `padding`. -/
abbrev nOut (m0 : MachineData) : Nat :=
  (wordsL m0.dmem (reg m0 .rdi) (xn m0) ++ vecFree m0.dmem (reg m0 .rdi)).length

/-- **The run's invariant**: `Tail` with the first `n` blocks given back, the `Witness` in RBX, RBP
kept. -/
structure Inv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (n : Nat)
    (st : MachineState) : Prop where
  tail : Tail tF rt S σ bl m0 mp (bl.take n) st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

section
variable (V : Pre tF rt S σ (wObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
include V

omit V [Host] in
theorem wObj_mem : (reg m0 .rdi, 40) ∈ wObj m0 := List.mem_singleton_self _

theorem tWithin {o n : Nat} (h : o + n ≤ 40) (hn : 0 < n) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) 40 :=
  within_add (V.obj _ wObj_mem).2.1 h hn

theorem got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

/-- The `Witness`'s environment is well formed. -/
theorem tEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) (ret : BitVec 64) : (tEnv m0 m ret).WF := by
  have hW : Within (reg m0 .rdi) 40 (reg m0 .rdi) 40 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := V.area_obj (st := ⟨m, 0⟩) hk wObj_mem hW (by decide)
  have hg := V.area_got (st := ⟨m, 0⟩) hk
  refine wf_of_list (fun x hx ↦ ?_)
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ho.1
    · exact hg.1
  · rcases List.mem_cons.mp he with rfl | he
    · exact ho.2
    · rw [List.mem_singleton] at he
      subst he
      exact hg.2
  · rw [List.mem_singleton] at he
    subst he
    exact V.apart_og wObj_mem hW (by simp)

/-- An extent's environment is well formed. -/
theorem lEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) {b : Blk} (hb : b ∈ bl)
    (hbd : b ∉ d) {c : BitVec 64}
    (hc : Within c 24 b.1 b.2) (ret : BitVec 64) : (lEnv m0 m c ret).WF := by
  have ha := V.area_blk (st := ⟨m, 0⟩) hk hb hbd hc (by decide)
  refine wf_of_list (fun x hx ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ha.1
  · rw [List.mem_singleton] at he
    subst he
    exact ha.2

/-- The frame's environment is well formed. -/
theorem nEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) : (nEnv m0 m).WF :=
  wf_of_list (fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩)
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

/-- **The block that holds the extents**, when there are some: their buffer `bo`, the block after
their `words`' blocks, in none of the blocks given back before. -/
theorem buf_blk (hB : BlOk m0 bl) (hnc : 0 < xn m0) :
    ∃ bo r, bl.take (nAt m0 (xn m0)) ++ bo :: r = bl ∧ bo.1 = xp m0 ∧
      Within (xp m0) (40 * xn m0) bo.1 bo.2 ∧ ∀ i ≤ xn m0, bo ∉ bl.take (nAt m0 i) := by
  have hcap : fieldOf m0.dmem (reg m0 .rdi) 0 ≠ 0 := by
    have h : xn m0 ≤ fieldOf m0.dmem (reg m0 .rdi) 0 := hB.ok
    omega
  have hpfx : wordsL m0.dmem (reg m0 .rdi) (xn m0) ++ [xp m0] <+: witnessFree m0.dmem (reg m0 .rdi) := by
    rw [← vecFree_ne hcap, witnessFree_eq]
    exact List.prefix_append _ _
  obtain ⟨bo, r, he, h1, -⟩ := take_next hB.addrs hpfx
  -- The block the reads lie in is `bo`: both live and contain the buffer's first byte.
  have hmem : (xp m0, 40 * xn m0) ∈ witnessReads m0.dmem (reg m0 .rdi) := by
    simp only [witnessReads, Nat.pos_iff_ne_zero.mp hnc, ↓reduceIte]
    exact List.mem_singleton_self _
  obtain ⟨b, hb, hW⟩ := hB.reads _ hmem
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hbb : b = bo := by
    by_contra hne
    have hap := apart_of_pairwise V.pre.2.2.1.2.1 (V.live b hb) (V.live bo hbo) hne
    have := hB.pos bo hbo
    unfold Within at hW
    unfold Apart at hap
    dsimp only at hW
    rw [h1] at hap
    omega
  subst hbb
  refine ⟨b, r, he, h1, hW, fun i hi ↦ not_mem_take V.nodup ?_ he⟩
  have h := (show wordsL m0.dmem (reg m0 .rdi) i <+: wordsL m0.dmem (reg m0 .rdi) (xn m0) from
    upToL_prefix _ hi).length_le
  simp only [nAt]
  omega

omit V in
theorem match_t {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 .rbx = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv m0 m ret) tS m := by
  have hm := match_ofMachine (m := m) (regions := [frm tF m0, (reg m0 .rdi, 40), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [56, 40, 8])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using hg i hi

section
variable {n : Nat} {st : MachineState}

include P in
/-- The GOT slot of `free` at a state of the run. -/
theorem Inv.got (I : Inv rt S σ bl m0 mp n st) : ∀ i < 8, st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (I.tail.get_got V P hi).trans ((got0 V) i hi)

include P in
theorem Inv.match_t (I : Inv rt S σ bl m0 mp n st) (ret : BitVec 64) : Match (tEnv m0 st.data ret) tS st.data :=
  ProverX64V3Clmul.DropGlue.Witness.match_t I.tail.rsp I.rbx (I.got V P) ret

include P in
/-- A word of the `Witness` at a state of the run: its entry value. -/
theorem Inv.tload (I : Inv rt S σ bl m0 mp n st) {o : Nat} (ho : o + 8 ≤ 40) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) := by
  have hW := (tWithin V) ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P wObj_mem hW⟩
  exact (V.area_obj (I.tail.kept P) wObj_mem hW (by decide)).1.1

include P in
/-- A word of a block not given back at a state of the run: its entry value. -/
theorem Inv.lload (I : Inv rt S σ bl m0 mp n st) {b : Blk} (hb : b ∈ bl) (hbd : b ∉ bl.take n)
    {c : BitVec 64} (hc : Within c 24 b.1 b.2) {o : Nat} (ho : o + 8 ≤ 24) (ret : BitVec 64) :
    (lEnv m0 st.data c ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (c + BitVec.ofNat 64 o) 8) := by
  have hb2 := (V.blk hb).2.2
  have hW : Within (c + BitVec.ofNat 64 o) 8 b.1 b.2 := by
    have h1 := within_add (hc.noWrap hb2) ho (by decide)
    unfold Within at h1 hc ⊢
    omega
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_blk V P hb hbd hW⟩
  exact (V.area_blk (I.tail.kept P) hb hbd hW (by decide)).1.1

end
end

/-! ## The extents' loop, its head, the extents' buffer, `padding` -/

section
variable (hp : Placed wCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre tF rt S σ (wObj m0) bl m0) (P : Pushed tF rt S σ m0 mp) (hB : BlOk m0 bl)

/-- **In the extents' loop**, at extent `i`: `Inv` with the blocks before extent `i` given back, R12
eight bytes into extent `i`, R13 `free`, R14 the extents' buffer, R15 the extents left. -/
structure LoopInv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (i : Nat)
    (st : MachineState) : Prop extends Inv rt S σ bl m0 mp (nAt m0 i) st where
  r12 : st.data.regs.get64 .r12 = extA m0.dmem (reg m0 .rdi) i + BitVec.ofInt 64 8
  r13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec
  r14 : st.data.regs.get64 .r14 = xp m0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (xn m0 - i)
  il : i < xn m0

/-- The end of the extents' loop, at the extents' `Vec`'s test (`25`). -/
abbrev LoopDone (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (k : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 25) ∧ Inv rt S σ bl m0 mp (nAt m0 (xn m0)) st ∧ st.data.regs.get64 .r14 = xp m0

include hp hdk hfree hSf V P hB in
/-- **The extents' loop**, from extent `i` on: every extent's `words` buffer given back. -/
theorem loop_spec : ∀ n i st, xn m0 - i = n →
    LoopInv rt S σ bl m0 mp i st → st.pc = Host.addrOf (k + 19) →
    Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k) st := by
  obtain ⟨hlen, -, l15, l19, l25, -, -, -, -, htest, hcall, hjmp, hinc, -⟩ := blocks
  have hnc : xn m0 < 2 ^ 64 := wordOf_lt8 _ _
  intro n
  induction n with
  | zero => intro i st hn L; exact absurd L.il (by omega)
  | succ n ih =>
  intro i st hn L hpc
  have hil := L.il
  obtain ⟨bo, r, he, hbo1, hW, hbod⟩ := (buf_blk V) hB (by omega)
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hbod' : bo ∉ bl.take (nAt m0 i) := hbod i (by omega)
  have hc : Within (extA m0.dmem (reg m0 .rdi) i) 24 bo.1 bo.2 := by
    have hnw := (V.blk hbo).2.2
    have h1 := within_add (hW.noWrap hnw) (n := 24) (o := 40 * i) (by omega) (by decide)
    show Within (xp m0 + BitVec.ofNat 64 (40 * i)) 24 bo.1 bo.2
    unfold Within at h1 hW ⊢
    omega
  -- The move on (`15`), from extent `i` done.
  have inc : ∀ st5, Inv rt S σ bl m0 mp (nAt m0 (i + 1)) st5 →
      st5.data.regs.get64 .r12 = extA m0.dmem (reg m0 .rdi) i + BitVec.ofInt 64 8 →
      st5.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec → st5.data.regs.get64 .r14 = xp m0 →
      st5.data.regs.get64 .r15 = BitVec.ofNat 64 (xn m0 - i) → st5.pc = Host.addrOf (k + 15) →
      Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k) st5 := by
    intro st5 I5 h12 h13 h14 h15 hpc5
    obtain ⟨S', x, hx, rfl, hmem, hsame, h15', h12'⟩ := hinc
    have hm := match_n (m0 := m0) I5.tail.rsp
    refine I5.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((nEnv_wf V) (I5.tail.kept P)) hm rfl hmem
      (hsame .rsp (by simp)) hpc5 fun st6 B6 hm6 _ hpc6 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r13, .r14], st6.data.regs.get64 r = st5.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm6 hsame hr
    have I6 : Inv rt S σ bl m0 mp (nAt m0 (i + 1)) st6 :=
      ⟨B6, (kp .rbx (by simp)).trans I5.rbx, (kp .rbp (by simp)).trans I5.rbp⟩
    have hcond : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval (nEnv m0 st5.data) =
        decide (i + 1 = xn m0) := by
      simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
      rw [show xn m0 - i = (xn m0 - (i + 1)) + 1 by omega, BitVec.ofNat_add]
      simp only [BitVec.add_sub_cancel]
      by_cases h : i + 1 = xn m0
      · simp [h]
      · have : BitVec.ofNat 64 (xn m0 - (i + 1)) ≠ 0#64 := fun e ↦ by
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        simp [h, this]
    rw [hcond] at hpc6
    by_cases hend : i + 1 = xn m0
    · simp only [hend, decide_true, ↓reduceIte] at hpc6
      refine .done _ ⟨by rw [hpc6]; exact hp.label l25, ?_, (kp .r14 (by simp)).trans h14⟩
      rw [← hend]
      exact I6
    · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
      refine ih (i + 1) st6 (by omega)
        { toInv := I6
          r12 := by
            rw [hm6.regs .r12 _ h12']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h12]
            show BitVec.ofNat 64 40 + (xp m0 + BitVec.ofNat 64 (40 * i) + BitVec.ofInt 64 8) =
              xp m0 + BitVec.ofNat 64 (40 * (i + 1)) + BitVec.ofInt 64 8
            rw [show 40 * (i + 1) = 40 * i + 40 by omega, BitVec.ofNat_add]
            generalize BitVec.ofNat 64 (40 * i) = y
            generalize BitVec.ofInt 64 8 = z
            generalize BitVec.ofNat 64 40 = w
            generalize xp m0 = c
            bv_omega
          r13 := (kp .r13 (by simp)).trans h13
          r14 := (kp .r14 (by simp)).trans h14
          r15 := by
            rw [hm6.regs .r15 _ h15']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
            rw [show xn m0 - i = (xn m0 - (i + 1)) + 1 by omega, BitVec.ofNat_add]
            simp
          il := by omega } ?_
      rw [hpc6, sl_len (by omega), show k + 15 + 4 = k + 19 by omega]
  -- Extent `i`'s `words`' capacity's test (`19`).
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := match_l (m0 := m0) (ret := 0) L.tail.rsp L.r12 L.r13
  have hcap0 : (lEnv m0 st.data (extA m0.dmem (reg m0 .rdi) i) 0).load 1 0 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (extA m0.dmem (reg m0 .rdi) i) 0) :=
    L.lload V P hbo hbod' hc (o := 0) (by decide) 0
  refine L.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((lEnv_wf V) (L.tail.kept P) hbo hbod' hc 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ lRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp (nAt m0 i) st1 :=
    ⟨B1, (kp .rbx (by simp)).trans L.rbx, (kp .rbp (by simp)).trans L.rbp⟩
  rw [cz_eval hcap0 (wordOf_lt8 _ _)] at hpc1
  have hch := wordsL_succ m0.dmem (reg m0 .rdi) i
  by_cases hz : fieldOf m0.dmem (extA m0.dmem (reg m0 .rdi) i) 0 = 0
  · -- No buffer: on to the move.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hn : nAt m0 (i + 1) = nAt m0 i := by
      simp only [nAt, hch, vecFree_zero hz, List.append_nil]
    exact inc st1 (by rw [hn]; exact I1) ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
      ((kp .r14 (by simp)).trans L.r14) ((kp .r15 (by simp)).trans L.r15) (by rw [hpc1]; exact hp.label l15)
  · -- The buffer given back (`22`), then the jump (`24`) to the move.
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    have hpre : wordsL m0.dmem (reg m0 .rdi) i ++ [ptrOf m0.dmem (extA m0.dmem (reg m0 .rdi) i) 1] <+:
        witnessFree m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz, ← hch, witnessFree_eq, List.append_assoc]
      exact (upToL_prefix _ hil).trans (List.prefix_append _ _)
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB.addrs hpre
    have hn1 : (wordsL m0.dmem (reg m0 .rdi) i ++ [ptrOf m0.dmem (extA m0.dmem (reg m0 .rdi) i) 1]).length =
        nAt m0 (i + 1) := by
      simp only [nAt, hch, vecFree_ne hz]
    rw [hn1] at hbt
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hcall
    have hm1' := match_l (m0 := m0) (ret := (Host.addrOf (k + 22 + (sl 22 2).length)).toBitVec)
      B1.rsp ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
    have hdv : (Sym.load 1 8 8).eval (lEnv m0 st1.data (extA m0.dmem (reg m0 .rdi) i)
        (Host.addrOf (k + 22 + (sl 22 2).length)).toBitVec) = b.1 := by
      rw [hb1]
      exact I1.lload V P hbo hbod' hc (o := 8) (by decide) _
    refine B1.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx' ((lEnv_wf V) (B1.kept P) hbo hbod' hc _) rfl
      hm1' rfl rfl hmem' hrsp' hkeep' hrdi' hdv
      (by rw [hpc1, show k + 19 + 3 = k + 22 by omega]) (r := rr)
      ⟨[], by rw [List.append_nil, hbe]⟩ fun st3 B3 hpc3 hsv3 _ ↦ ?_
    have kc : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (hsv3 r hr).trans (kp r (by cases r <;> simp_all [calleeSaved, lRegs]))
    obtain ⟨S3, x3, hx3, rfl, hmem3, hsame3⟩ := hjmp
    have hm3 := match_n (m0 := m0) B3.rsp
    refine B3.jump hdk (sl_in hp (by omega) (by decide)) hx3 ((nEnv_wf V) (B3.kept P)) hm3 rfl hmem3
      (hsame3 .rsp (by simp))
      (by rw [hpc3, sl_len (by omega), show k + 22 + 2 = k + 24 by omega])
      fun st4 B4 hm4 _ hpc4 ↦ ?_
    have k4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (kept_of_same hm3 hm4 hsame3 (by cases r <;> simp_all [calleeSaved, lRegs])).trans (kc r hr)
    refine inc st4 ⟨by rw [hbt]; exact B4, (k4 .rbx rfl).trans L.rbx, (k4 .rbp rfl).trans L.rbp⟩
      ((k4 .r12 rfl).trans L.r12) ((k4 .r13 rfl).trans L.r13) ((k4 .r14 rfl).trans L.r14) ((k4 .r15 rfl).trans L.r15)
      (by rw [hpc4]; exact hp.label l15)

include hp hdk hfree hSf V P hB in
/-- **The extents**, from the prologue's branch: their `words` buffers given back. -/
theorem head_spec (st : MachineState)
    (I : Inv rt S σ bl m0 mp (nAt m0 0) st) (h14 : st.data.regs.get64 .r14 = xp m0)
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (xn m0))
    (hpc : st.pc = if xn m0 = 0 then Host.addrOf (k + 25) else Host.addrOf (k + 11)) :
    Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k) st := by
  obtain ⟨hlen, -, -, l19, -, -, -, -, hsetup, -⟩ := blocks
  by_cases hz : xn m0 = 0
  · simp only [hz, ↓reduceIte] at hpc
    refine .done _ ⟨hpc, ?_, h14⟩
    rw [hz]
    exact I
  · simp only [hz, ↓reduceIte] at hpc
    obtain ⟨S', x, hx, rfl, hmem, hsame, h12', h13'⟩ := hsetup
    have hm := I.match_t V P 0
    refine I.tail.jump hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
      (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm1 hsame hr
    exact loop_spec hp hdk hfree hSf V P hB _ 0 st1 rfl
      { toInv := ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
        r12 := by
          rw [hm1.regs .r12 _ h12']
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h14]
          show xp m0 + BitVec.ofNat 64 8 = xp m0 + BitVec.ofNat 64 (40 * 0) + BitVec.ofInt 64 8
          rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, Nat.mul_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        r13 := by rw [hm1.regs .r13 _ h13']; rfl
        r14 := (kp .r14 (by simp)).trans h14
        r15 := (kp .r15 (by simp)).trans h15
        il := Nat.pos_of_ne_zero hz } (by rw [hpc1]; exact hp.label l19)

include hp hdk hfree hSf V P hB in
/-- **The extents' `Vec`** (`25`): its buffer given back, on to `padding` (`30`). -/
theorem outer_spec (st : MachineState) (hst : LoopDone rt S σ bl m0 mp k st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 30) ∧
      Inv rt S σ bl m0 mp (nOut m0) st') st := by
  obtain ⟨hlen, -, -, -, -, l30, -, -, -, -, -, -, -, hotest, hocall, -⟩ := blocks
  obtain ⟨hpc, I, h14⟩ := hst
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hotest
  have hm := I.match_t V P 0
  have hcap : (tEnv m0 st.data 0).load 1 0 8 = BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi) 0) :=
    I.tload V P (o := 0) (by decide) 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp (nAt m0 (xn m0)) st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
  rw [cz_eval hcap (wordOf_lt8 _ _)] at hpc1
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi) 0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    refine .done _ ⟨by rw [hpc1, hp.label l30], ?_⟩
    have : nOut m0 = nAt m0 (xn m0) := by simp only [nOut, nAt, vecFree_zero hz, List.append_nil]
    rw [this]
    exact I1
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    have hpre : wordsL m0.dmem (reg m0 .rdi) (xn m0) ++ [xp m0] <+: witnessFree m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz, witnessFree_eq]
      exact List.prefix_append _ _
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB.addrs hpre
    have hn1 : (wordsL m0.dmem (reg m0 .rdi) (xn m0) ++ [xp m0]).length = nOut m0 := by
      simp only [nOut, vecFree_ne hz]
    rw [hn1] at hbt
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hocall
    refine B1.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx' ((tEnv_wf V) (B1.kept P) _) rfl
      (I1.match_t V P _) rfl rfl hmem' hrsp' hkeep' hrdi'
      (by show st1.data.regs.get64 .r14 = b.1; rw [hb1]; exact (kp .r14 (by simp)).trans h14)
      (by rw [hpc1, show k + 25 + 3 = k + 28 by omega])
      (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩
      fun st3 B3 hpc3 hsv3 _ ↦ .done _ ⟨?_, ?_, (hsv3 .rbx rfl).trans I1.rbx, (hsv3 .rbp rfl).trans I1.rbp⟩
    · rw [hpc3, sl_len (by omega), show k + 28 + 2 = k + 30 by omega]
    · rw [hbt]
      exact B3

include hp hdk hfree hSf V P hB in
/-- **`padding`** (`30`): its `words`' buffer given back by a tail call of `free` (`33`), or the
return (`40`). -/
theorem end_spec (st : MachineState) (hpc : st.pc = Host.addrOf (k + 30)) (I : Inv rt S σ bl m0 mp (nOut m0) st) :
    Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  obtain ⟨hlen, -, -, -, -, -, l40, -, -, -, -, -, -, -, -, hptest, hcall, hret⟩ := blocks
  have hall := take_all hB.addrs
  rw [witnessFree_eq] at hall
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hptest
  have hm := I.match_t V P 0
  have hcap : (tEnv m0 st.data 0).load 1 24 8 = BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + 24#64) 0) := by
    rw [fieldOf_pad]
    exact I.tload V P (o := 24 + 8 * 0) (by decide) 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp (nOut m0) st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
  have hcov : ∀ {Sx : SState}, Sx.reg .rbp = some (.reg .rbp) → Cover tF m0 st1 Sx := by
    intro Sx hbp
    refine Cover.of fun r hr ↦ ?_
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inr ⟨I1.rbp, hbp⟩
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  rw [le24_eval hcap (wordOf_lt8 _ _)] at hpc1
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi + 24#64) 0 = 0 ∨ 2 ^ 63 ≤ fieldOf m0.dmem (reg m0 .rdi + 24#64) 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hd : bl.take (nOut m0) = bl := by
      rw [show nOut m0 = (wordsL m0.dmem (reg m0 .rdi) (xn m0) ++ vecFree m0.dmem (reg m0 .rdi) ++
        optVecFree m0.dmem (reg m0 .rdi + 24#64)).length by simp only [nOut, optVecFree_none hz, List.append_nil]]
      exact hall
    have B1' := B1
    rw [hd] at B1'
    obtain ⟨SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hbpR⟩ := hret
    exact ret_done V P hdk B1' (rest := [(reg m0 .rdi, 40), (gotAddr "free", 8)]) (sl_in hp (by omega) (by decide))
      hxR ((tEnv_wf V) (B1.kept P) 0) (I1.match_t V P 0) hmemR hrspR hsvR (hcov hbpR)
      (by rw [hpc1]; exact hp.label l40)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    have hpre : wordsL m0.dmem (reg m0 .rdi) (xn m0) ++ vecFree m0.dmem (reg m0 .rdi) ++
        [ptrOf m0.dmem (reg m0 .rdi + 24#64) 1] <+: witnessFree m0.dmem (reg m0 .rdi) := by
      rw [← optVecFree_some hz, witnessFree_eq]
    obtain ⟨b, -, -, hb1, hbt⟩ := take_next hB.addrs hpre
    have hend : bl.take (nOut m0) ++ [b] = bl := by
      rw [← hbt, show (wordsL m0.dmem (reg m0 .rdi) (xn m0) ++ vecFree m0.dmem (reg m0 .rdi) ++
        [ptrOf m0.dmem (reg m0 .rdi + 24#64) 1]).length = (wordsL m0.dmem (reg m0 .rdi) (xn m0) ++
          vecFree m0.dmem (reg m0 .rdi) ++ optVecFree m0.dmem (reg m0 .rdi + 24#64)).length by
        rw [optVecFree_some hz]]
      exact hall
    obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hbpC, hrdiC⟩ := hcall
    refine free_done V P hdk hSf hfree hend B1 (rest := [(reg m0 .rdi, 40), (gotAddr "free", 8)])
      (sl_in hp (by omega) (by decide)) hxC ((tEnv_wf V) (B1.kept P) 0) (I1.match_t V P 0) hmemC hrspC hsvC
      (hcov hbpC) hrdiC ?_ (by rw [hpc1, show k + 30 + 3 = k + 33 by omega])
    show (tEnv m0 st1.data 0).load 1 32 8 = b.1
    rw [hb1, ptrOf, fieldOf_pad]
    exact I1.tload V P (o := 24 + 8 * 1) (by decide) 0

end

/-! ## The contract -/

section

/-- The drop's precondition from `WitnessDropSpec`'s, its stack `S - 48` for `free`. -/
theorem pre_of {S : Nat} (hS : 48 ≤ S)
    (h : GluePre rt S σ [(reg m0 .rdi, 40)] (witnessFree m0.dmem (reg m0 .rdi))
      (witnessReads m0.dmem (reg m0 .rdi)) bl m0) :
    Pre tF rt (S - 48) σ (wObj m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  obtain ⟨hmap, hnw, hown⟩ := hobj _ List.mem_cons_self
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  rw [List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hnw, fun i hi ↦ by rw [eS]; exact hown i hi, hga _ List.mem_cons_self⟩

/-- **`drop_glue::<Witness>` meets `WitnessDropSpec`**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 48` bytes of stack. -/
theorem witnessDrop_spec (hp : Placed wCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) :
    WitnessDropSpec rt S := by
  intro σ bl m0 ⟨hok, hpre⟩
  have V := pre_of (by omega) hpre
  have hB : BlOk m0 bl := ⟨hpre.2.2.2.2.1, hok, fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2, hpre.2.2.2.2.2.2.2.2⟩
  have hSf : Sf ≤ S - 48 := by omega
  have eSS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  obtain ⟨hlen, l0, -, -, l25, -, -, hent, -⟩ := blocks
  rw [hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done tF rt (S - 48) σ bl m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost⟩
  -- The prologue (`0` to `11`): the pushes, the `Witness` in RBX, the extents' buffer and count.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrbx1, hrbp1, h14', h15'⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm tF m0, (reg m0 .rdi, 40)] (fun _ ↦ 0) 0
  have hW8 := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) wObj_mem (tWithin (o := 8) (n := 8) V (by decide) (by decide))
    (by decide)
  have hW16 := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) wObj_mem (tWithin (o := 16) (n := 8) V (by decide) (by decide))
    (by decide)
  have hT : Within (reg m0 .rdi) 40 (reg m0 .rdi) 40 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hTa := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) wObj_mem hT (by decide)
  have hwf : env0.WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h), V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 40)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e8 : env0.load 1 8 8 = xp m0 := by
    show _ = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8)
    exact LibcWitness.load_of_wordAt ⟨hW8.1.1, rfl⟩
  have e16 : env0.load 1 16 8 = BitVec.ofNat 64 (xn m0) := by
    show _ = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 16) 8)
    exact LibcWitness.load_of_wordAt ⟨hW16.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (tz 16) label_5) (Host.addrOf (k + 0 + (sl 0 11).length)) st)
    (sl_in hp (by omega) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv rt (S - 48) σ bl m0 st1.data (nAt m0 0) st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩,
      by rw [hm1.regs .rbx _ hrbx1]; exact BitVec.add_zero _, by rw [hm1.regs .rbp _ hrbp1]; rfl⟩
  simp only [PcOk] at hpc1
  rw [tz_eval e16 (wordOf_lt8 _ _), sl_len (by omega)] at hpc1
  refine Eventually.bind (head_spec hp hdk hfree hSf V P hB st1 I0
    (by rw [hm1.regs .r14 _ h14']; exact e8) (by rw [hm1.regs .r15 _ h15']; exact e16) ?_)
    fun st2 h2 ↦ Eventually.bind (outer_spec hp hdk hfree hSf V P hB st2 h2)
      fun st3 ⟨hpc3, I3⟩ ↦ end_spec hp hdk hfree hSf V P hB st3 hpc3 I3
  rw [hpc1]
  by_cases hz : xn m0 = 0
  · simp only [hz, decide_true, ↓reduceIte]
    exact hp.label l25
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

end

end

#guard_axioms witnessDrop_spec

end ProverX64V3Clmul.DropGlue.Witness
