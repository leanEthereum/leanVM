module

public import ProverX64V3Clmul.DropGlue.VecVec.Exec
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverX64V3Clmul.DropGlue.Contract
public import ProverAsm.Heavy

/-!
# The drops of `K` `Vec<Vec<T>>`s meet their contracts (x86-64)

A drop of `K` `Vec<Vec<T>>`s (`Sh`, checked by `Sh.Ok`) frees, in order, the addresses
`vecVecsFree K` lists: each row's chunks' buffers, then its chunks' `Vec`'s buffer. The caller names
the blocks `bl` at those addresses, so the run's blocks given back are always a prefix of `bl`,
`bl.take n` after the first `n` addresses (`RowSet.take_next`). What the drop reads of a row's
chunks lies in the row's chunks' buffer (`hdr_blk`, from `FieldsOk`), which the drop frees after
them.

The run is `drop_glue::<RowSet>`'s (`RowSet.Spec`) for `K` rows `24` bytes apart, the value and the
chunks' buffer in `Sh.rT` and `Sh.rB`: the registers the run keeps (`Inv`), the chunks' loop
(`loop_spec`), a row's chunks (`chunks_spec`), a row's head (`head_spec`), the end of a row but the
last (`outer_spec`), the last's (`end_spec`), the rows after the first (`rest_spec`); `drop_spec`
assembles them. `drop_spec_one` restates it for `K = 1`, a `Vec<Vec<T>>` alone.

`vecVecDrop_spec`, `vecVec2Drop_spec` and `vecVec3Drop_spec` are `VecVecDropSpec`,
`VecVec2DropSpec` and `VecVec3DropSpec`.
-/

namespace ProverX64V3Clmul.DropGlue.VecVec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (tF lS nS Runs Same tz cz lRegs upToL upToL_zero upToL_succ
  upToL_prefix hdr chunksL chunksL_succ vecFree_zero vecFree_ne wordOf_lt8 take_next take_all
  not_mem_take bytes_of_wordAt tz_eval cz_eval kept_of_same lEnv nEnv match_l match_n)

/-! ## The addresses in the order the drop frees them -/

@[expose] public section

/-- Row `j` of the value at `T`. -/
abbrev ra (T : BitVec 64) (j : Nat) : BitVec 64 := T + BitVec.ofNat 64 (24 * j)

/-- The addresses the first `j` rows free. -/
def rowsL (d : DataMem) (T : BitVec 64) (j : Nat) : List (BitVec 64) :=
  upToL (fun j ↦ vecVecFree d (ra T j)) j

/-- What the drop needs of the blocks `bl` it frees from the value at RDI: at `vecVecsFree`'s
addresses, none empty, each row within its capacity, what it reads in them inside one. -/
structure BlOk [Kraken.Labels] (sh : Sh) (m0 : MachineData) (bl : List Blk) : Prop where
  addrs : bl.map (·.1) = vecVecsFree sh.K m0.dmem (reg m0 .rdi)
  ok : FieldsOk 24 sh.K m0.dmem (reg m0 .rdi)
  pos : ∀ b ∈ bl, 0 < b.2
  reads : ∀ r ∈ vecVecsReads sh.K m0.dmem (reg m0 .rdi), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2

end

public section

theorem vecVecsFree_eq (K : Nat) (d : DataMem) (T : BitVec 64) : vecVecsFree K d T = rowsL d T K := rfl

theorem rowsL_succ (d : DataMem) (T : BitVec 64) (j : Nat) :
    rowsL d T (j + 1) = rowsL d T j ++ chunksL d (ra T j) (fieldOf d (ra T j) 2) ++ vecFree d (ra T j) := by
  rw [rowsL, upToL_succ, List.append_assoc]
  rfl

/-- Row `j`'s field `f`, a word of the value. -/
theorem fieldOf_ra (d : DataMem) (T : BitVec 64) (j f : Nat) :
    fieldOf d (ra T j) f = wordOf d (T + BitVec.ofNat 64 (24 * j + 8 * f)) 8 := by
  rw [fieldOf, ra, add_add_ofNat]

/-- **`FieldsOk` is satisfiable**: it holds of empty `Vec`s (every word `0`), here memory reading
`0` everywhere. -/
theorem fieldsOk_empty (stride k : Nat) (a : BitVec 64) : FieldsOk stride k (∅ : DataMem) a := by
  intro j _
  simp [VecOk, fieldOf, wordOf]

/-- **`VecOk` is satisfiable**: it holds of an empty `Vec`. -/
theorem vecOk_empty (a : BitVec 64) : VecOk (∅ : DataMem) a := by
  simp [VecOk, fieldOf, wordOf]

/-- One `Vec<Vec<T>>`'s addresses are `vecVecsFree 1`'s. -/
theorem vecVecsFree_one (d : DataMem) (a : BitVec 64) : vecVecsFree 1 d a = vecVecFree d a := by
  simp [vecVecsFree, fieldsFree, arrayFree]

theorem vecVecsReads_one (d : DataMem) (a : BitVec 64) : vecVecsReads 1 d a = vecVecReads d a := by
  simp [vecVecsReads, fieldsReads]

theorem fieldsOk_one (d : DataMem) (a : BitVec 64) : FieldsOk 24 1 d a ↔ VecOk d a := by
  simp [FieldsOk]

/-- The value's register is callee-saved. -/
theorem rT_saved (sh : Sh) : calleeSaved sh.rT = true := by
  unfold Sh.rT; split <;> rfl

/-- The chunks' buffer's register is callee-saved. -/
theorem rB_saved (sh : Sh) : calleeSaved sh.rB = true := by
  unfold Sh.rB; split <;> rfl

/-- The registers a move to the next chunk keeps include the value's and the buffer's. -/
theorem rT_mem (sh : Sh) : sh.rT ∈ [Reg64.rsp, .rbx, .rbp, .r13, .r14] := by
  unfold Sh.rT; split <;> simp

theorem rB_mem (sh : Sh) : sh.rB ∈ [Reg64.rsp, .rbx, .rbp, .r13, .r14] := by
  unfold Sh.rB; split <;> simp

theorem rT_memL (sh : Sh) : sh.rT ∈ lRegs := by
  unfold Sh.rT; split <;> simp

theorem rB_memL (sh : Sh) : sh.rB ∈ lRegs := by
  unfold Sh.rB; split <;> simp

theorem Sh.sl_len {sh : Sh} {a n : Nat} (h : a + n ≤ sh.code.length) : (sh.sl a n).length = n := by
  simp only [Sh.sl, List.length_take, List.length_drop]
  omega

theorem Sh.sl_in [Host] {sh : Sh} {k a n : Nat} (hp : Placed sh.code k) (h : a + n ≤ sh.code.length)
    (hn : 0 < n) : (sh.sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sh.sl a n).IsInfixAt sh.code a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [Sh.sl_len h]; exact hn))

end

/-! ## The run -/

public section
variable [Host] {sh : Sh} {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData}
  {bl : List Blk}

/-- The value's region, the drop's one object. -/
abbrev tObj (sh : Sh) (m0 : MachineData) : List Blk := [(reg m0 .rdi, sh.size)]

/-- The environment of the value's blocks: the frame, the value and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (sh : Sh) (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (reg m0 .rdi, sh.size), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- Row `j`'s chunks' buffer. -/
abbrev cpJ (m0 : MachineData) (j : Nat) : BitVec 64 := ptrOf m0.dmem (ra (reg m0 .rdi) j) 1

/-- Row `j`'s number of chunks. -/
abbrev ncJ (m0 : MachineData) (j : Nat) : Nat := fieldOf m0.dmem (ra (reg m0 .rdi) j) 2

/-- The number of blocks given back before row `j`'s chunk `i`. -/
abbrev nAt (m0 : MachineData) (j i : Nat) : Nat :=
  (rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) i).length

/-- The number of blocks given back before row `j`. -/
abbrev nRow (m0 : MachineData) (j : Nat) : Nat := (rowsL m0.dmem (reg m0 .rdi) j).length

/-- **The run's invariant**: `Tail` with the first `n` blocks given back, the value in `rT`, RBP
kept. -/
structure Inv (sh : Sh) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData)
    (n : Nat) (st : MachineState) : Prop where
  tail : Tail tF rt S σ bl m0 mp (bl.take n) st
  rT : st.data.regs.get64 sh.rT = reg m0 .rdi
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

section
variable (hsh : sh.Ok) (V : Pre tF rt S σ (tObj sh m0) bl m0) (P : Pushed tF rt S σ m0 mp)
include V

omit V [Host] in
theorem tObj_mem : (reg m0 .rdi, sh.size) ∈ tObj sh m0 := List.mem_singleton_self _

theorem tWithin {o n : Nat} (h : o + n ≤ sh.size) (hn : 0 < n) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) sh.size :=
  within_add (V.obj _ tObj_mem).2.1 h hn

theorem got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

include hsh in
/-- The value's environment is well formed. -/
theorem tEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) (ret : BitVec 64) : (tEnv sh m0 m ret).WF := by
  have := hsh.pos; have := hsh.fits
  have hW : Within (reg m0 .rdi) sh.size (reg m0 .rdi) sh.size := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := V.area_obj (st := ⟨m, 0⟩) hk tObj_mem hW (by omega)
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
    exact V.apart_og tObj_mem hW (by omega)

/-- A chunk's environment is well formed. -/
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

/-- **The block that holds what row `j`'s drop reads**, when it has chunks: its chunks' buffer
`bo`, the block after the row's chunks', in none of the blocks given back before. -/
theorem hdr_blk (hB : BlOk sh m0 bl) {j : Nat} (hj : j < sh.K) (hnc : 0 < ncJ m0 j) :
    ∃ bo r, bl.take (nAt m0 j (ncJ m0 j)) ++ bo :: r = bl ∧ bo.1 = cpJ m0 j ∧
      Within (cpJ m0 j) (24 * ncJ m0 j) bo.1 bo.2 ∧ ∀ i ≤ ncJ m0 j, bo ∉ bl.take (nAt m0 j i) := by
  have hcap : fieldOf m0.dmem (ra (reg m0 .rdi) j) 0 ≠ 0 := by
    have h : fieldOf m0.dmem (ra (reg m0 .rdi) j) 2 ≤ fieldOf m0.dmem (ra (reg m0 .rdi) j) 0 := hB.ok j hj
    have hn : 0 < fieldOf m0.dmem (ra (reg m0 .rdi) j) 2 := hnc
    omega
  have hpfx : rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++ [cpJ m0 j] <+:
      vecVecsFree sh.K m0.dmem (reg m0 .rdi) := by
    rw [← vecFree_ne hcap, ← rowsL_succ, vecVecsFree_eq]
    exact upToL_prefix _ (by omega)
  obtain ⟨bo, r, he, h1, -⟩ := take_next hB.addrs hpfx
  -- The block the reads lie in is `bo`: both live and contain the buffer's first byte.
  have hmem : (cpJ m0 j, 24 * ncJ m0 j) ∈ vecVecsReads sh.K m0.dmem (reg m0 .rdi) :=
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by
      have hne : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (24 * j)) 2 ≠ 0 := Nat.pos_iff_ne_zero.mp hnc
      simp only [vecVecReads, hne, ↓reduceIte]
      exact List.mem_singleton_self _⟩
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
  have h := (show chunksL m0.dmem (ra (reg m0 .rdi) j) i <+: chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) from
    upToL_prefix _ hi).length_le
  simp only [nAt, List.length_append]
  omega

omit V in
theorem match_t {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 sh.rT = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv sh m0 m ret) sh.tS m := by
  have hm := match_ofMachine (m := m) (regions := [frm tF m0, (reg m0 .rdi, sh.size), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [56, sh.size, 8])
    (known := [(.rsp, .ptr 0 8), (sh.rT, .ptr 1 0)]) (labels := []) (bounds := [])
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
theorem Inv.got (I : Inv sh rt S σ bl m0 mp n st) : ∀ i < 8, st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (I.tail.get_got V P hi).trans ((got0 V) i hi)

include P in
theorem Inv.match_t (I : Inv sh rt S σ bl m0 mp n st) (ret : BitVec 64) :
    Match (tEnv sh m0 st.data ret) sh.tS st.data :=
  ProverX64V3Clmul.DropGlue.VecVec.match_t I.tail.rsp I.rT (I.got V P) ret

include P in
/-- A word of the value at a state of the run: its entry value. -/
theorem Inv.tload (I : Inv sh rt S σ bl m0 mp n st) {o : Nat} (ho : o + 8 ≤ sh.size) (ret : BitVec 64) :
    (tEnv sh m0 st.data ret).load 1 o 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) := by
  have hW := (tWithin V) ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P tObj_mem hW⟩
  exact (V.area_obj (I.tail.kept P) tObj_mem hW (by decide)).1.1

include P in
/-- Row `j`'s field `f` at a state of the run. -/
theorem Inv.rload (I : Inv sh rt S σ bl m0 mp n st) {j f : Nat} (hj : 24 * j + 8 * f + 8 ≤ sh.size)
    (ret : BitVec 64) :
    (tEnv sh m0 st.data ret).load 1 (24 * j + 8 * f) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (ra (reg m0 .rdi) j) f) := by
  rw [I.tload V P hj ret, fieldOf_ra]

include P in
/-- A word of a block not given back at a state of the run: its entry value. -/
theorem Inv.lload (I : Inv sh rt S σ bl m0 mp n st) {b : Blk} (hb : b ∈ bl) (hbd : b ∉ bl.take n)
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

/-! ## The chunks' loop, a row, the rows, the end -/

section
variable (hsh : sh.Ok) (hp : Placed sh.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre tF rt S σ (tObj sh m0) bl m0) (P : Pushed tF rt S σ m0 mp) (hB : BlOk sh m0 bl)

omit [Host] in
/-- Row `j`'s three words lie in the value. -/
theorem Sh.Ok.row_fits {sh : Sh} (hsh : sh.Ok) {j : Nat} (hj : j < sh.K) : 24 * j + 24 ≤ sh.size := by
  have := hsh.fits
  omega

/-- **In the chunks' loop** of row `j`, at chunk `i`: `Inv` with the blocks before chunk `i` given
back, R12 eight bytes into chunk `i`'s `Vec`, R13 `free`, `rB` the chunks' buffer, R15 the chunks
left. -/
structure LoopInv (sh : Sh) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData)
    (j i : Nat) (st : MachineState) : Prop extends Inv sh rt S σ bl m0 mp (nAt m0 j i) st where
  r12 : st.data.regs.get64 .r12 = hdr m0.dmem (ra (reg m0 .rdi) j) i + BitVec.ofInt 64 8
  r13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec
  rB : st.data.regs.get64 sh.rB = cpJ m0 j
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (ncJ m0 j - i)
  il : i < ncJ m0 j

/-- The end of row `j`'s chunks' loop, at its end's test. -/
abbrev LoopDone (sh : Sh) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData)
    (k j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + (rs j + 19)) ∧ Inv sh rt S σ bl m0 mp (nAt m0 j (ncJ m0 j)) st ∧
    st.data.regs.get64 sh.rB = cpJ m0 j

include hsh hp hdk hfree hSf V P hB in
/-- **The chunks' loop of row `j`**, from chunk `i` on: every chunk's buffer given back. -/
theorem loop_spec {j : Nat} (hj : j < sh.K) : ∀ n i st, ncJ m0 j - i = n →
    LoopInv sh rt S σ bl m0 mp j i st → st.pc = Host.addrOf (k + (rs j + 13)) →
    Eventually (step1 Host.exe) (LoopDone sh rt S σ bl m0 mp k j) st := by
  obtain ⟨hlen, l9, l13, l19, -, -, htest, hcall, hjmp, hinc, -⟩ := hsh.rows j hj
  have hnc : ncJ m0 j < 2 ^ 64 := wordOf_lt8 _ _
  intro n
  induction n with
  | zero => intro i st hn L; exact absurd L.il (by omega)
  | succ n ih =>
  intro i st hn L hpc
  have hil := L.il
  obtain ⟨bo, r, he, hbo1, hW, hbod⟩ := (hdr_blk V) hB hj (by omega)
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hbod' : bo ∉ bl.take (nAt m0 j i) := hbod i (by omega)
  have hc : Within (hdr m0.dmem (ra (reg m0 .rdi) j) i) 24 bo.1 bo.2 := by
    have hnw := (V.blk hbo).2.2
    have h1 := within_add (hW.noWrap hnw) (n := 24) (o := 24 * i) (by omega) (by decide)
    show Within (cpJ m0 j + BitVec.ofNat 64 (24 * i)) 24 bo.1 bo.2
    unfold Within at h1 hW ⊢
    omega
  -- The move on (`+9`), from chunk `i` done.
  have inc : ∀ st5, Inv sh rt S σ bl m0 mp (nAt m0 j (i + 1)) st5 →
      st5.data.regs.get64 .r12 = hdr m0.dmem (ra (reg m0 .rdi) j) i + BitVec.ofInt 64 8 →
      st5.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec → st5.data.regs.get64 sh.rB = cpJ m0 j →
      st5.data.regs.get64 .r15 = BitVec.ofNat 64 (ncJ m0 j - i) → st5.pc = Host.addrOf (k + (rs j + 9)) →
      Eventually (step1 Host.exe) (LoopDone sh rt S σ bl m0 mp k j) st5 := by
    intro st5 I5 h12 h13 h14 h15 hpc5
    obtain ⟨S', x, hx, rfl, hmem, hsame, h15', h12'⟩ := hinc
    have hm := match_n (m0 := m0) I5.tail.rsp
    refine I5.tail.test hdk (Sh.sl_in hp (by omega) (by decide)) hx ((nEnv_wf V) (I5.tail.kept P)) hm rfl hmem
      (hsame .rsp (by simp)) hpc5 fun st6 B6 hm6 _ hpc6 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r13, .r14], st6.data.regs.get64 r = st5.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm6 hsame hr
    have I6 : Inv sh rt S σ bl m0 mp (nAt m0 j (i + 1)) st6 :=
      ⟨B6, (kp sh.rT (rT_mem sh)).trans I5.rT, (kp .rbp (by simp)).trans I5.rbp⟩
    have hcond : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval (nEnv m0 st5.data) =
        decide (i + 1 = ncJ m0 j) := by
      simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
      rw [show ncJ m0 j - i = (ncJ m0 j - (i + 1)) + 1 by omega, BitVec.ofNat_add]
      simp only [BitVec.add_sub_cancel]
      by_cases h : i + 1 = ncJ m0 j
      · simp [h]
      · have : BitVec.ofNat 64 (ncJ m0 j - (i + 1)) ≠ 0#64 := fun e ↦ by
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        simp [h, this]
    rw [hcond] at hpc6
    by_cases hend : i + 1 = ncJ m0 j
    · simp only [hend, decide_true, ↓reduceIte] at hpc6
      refine .done _ ⟨by rw [hpc6]; exact hp.label l19, ?_, (kp sh.rB (rB_mem sh)).trans h14⟩
      rw [← hend]
      exact I6
    · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
      refine ih (i + 1) st6 (by omega)
        { toInv := I6
          r12 := by
            rw [hm6.regs .r12 _ h12']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h12]
            show BitVec.ofNat 64 24 + (cpJ m0 j + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 8) =
              cpJ m0 j + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofInt 64 8
            rw [show 24 * (i + 1) = 24 * i + 24 by omega, BitVec.ofNat_add]
            generalize BitVec.ofNat 64 (24 * i) = y
            generalize BitVec.ofInt 64 8 = z
            generalize BitVec.ofNat 64 24 = w
            generalize cpJ m0 j = c
            bv_omega
          r13 := (kp .r13 (by simp)).trans h13
          rB := (kp sh.rB (rB_mem sh)).trans h14
          r15 := by
            rw [hm6.regs .r15 _ h15']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
            rw [show ncJ m0 j - i = (ncJ m0 j - (i + 1)) + 1 by omega, BitVec.ofNat_add]
            simp
          il := by omega } ?_
      rw [hpc6, Sh.sl_len (by omega), show k + (rs j + 9) + 4 = k + (rs j + 13) by omega]
  -- Chunk `i`'s capacity's test (`+13`).
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := match_l (m0 := m0) (ret := 0) L.tail.rsp L.r12 L.r13
  have hcap0 : (lEnv m0 st.data (hdr m0.dmem (ra (reg m0 .rdi) j) i) 0).load 1 0 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 0) :=
    L.lload V P hbo hbod' hc (o := 0) (by decide) 0
  refine L.tail.test hdk (Sh.sl_in hp (by omega) (by decide)) hx ((lEnv_wf V) (L.tail.kept P) hbo hbod' hc 0) hm rfl
    hmem (hsame .rsp (by simp)) hpc fun st1 B1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ lRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv sh rt S σ bl m0 mp (nAt m0 j i) st1 :=
    ⟨B1, (kp sh.rT (rT_memL sh)).trans L.rT, (kp .rbp (by simp)).trans L.rbp⟩
  rw [cz_eval hcap0 (wordOf_lt8 _ _)] at hpc1
  have hch := chunksL_succ m0.dmem (ra (reg m0 .rdi) j) i
  by_cases hz : fieldOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 0 = 0
  · -- No buffer: on to the move.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hn : nAt m0 j (i + 1) = nAt m0 j i := by
      simp only [nAt, hch, vecFree_zero hz, List.append_nil]
    exact inc st1 (by rw [hn]; exact I1) ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
      ((kp sh.rB (rB_memL sh)).trans L.rB) ((kp .r15 (by simp)).trans L.r15) (by rw [hpc1]; exact hp.label l9)
  · -- The buffer given back (`+16`), then the jump (`+18`) to the move.
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Sh.sl_len (by omega)] at hpc1
    have hpre : rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) i ++
        [ptrOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 1] <+: vecVecsFree sh.K m0.dmem (reg m0 .rdi) := by
      rw [List.append_assoc, ← vecFree_ne hz, ← hch, vecVecsFree_eq]
      have h1 : chunksL m0.dmem (ra (reg m0 .rdi) j) (i + 1) <+: chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) :=
        upToL_prefix _ (by omega)
      have h2 : rowsL m0.dmem (reg m0 .rdi) (j + 1) <+: rowsL m0.dmem (reg m0 .rdi) sh.K :=
        upToL_prefix _ (by omega)
      rw [rowsL_succ] at h2
      exact (((List.prefix_append_right_inj _).mpr h1).trans (List.prefix_append _ _)).trans h2
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB.addrs hpre
    have hn1 : (rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) i ++
        [ptrOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 1]).length = nAt m0 j (i + 1) := by
      simp only [nAt, hch, vecFree_ne hz, List.append_assoc]
    rw [hn1] at hbt
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hcall
    have hm1' := match_l (m0 := m0) (ret := (Host.addrOf (k + (rs j + 16) + (sh.sl (rs j + 16) 2).length)).toBitVec)
      B1.rsp ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
    have hdv : (Sym.load 1 8 8).eval (lEnv m0 st1.data (hdr m0.dmem (ra (reg m0 .rdi) j) i)
        (Host.addrOf (k + (rs j + 16) + (sh.sl (rs j + 16) 2).length)).toBitVec) = b.1 := by
      rw [hb1]
      exact I1.lload V P hbo hbod' hc (o := 8) (by decide) _
    refine B1.call V P hdk hSf hfree (Sh.sl_in hp (by omega) (by decide)) hx' ((lEnv_wf V) (B1.kept P) hbo hbod' hc _)
      rfl hm1' rfl rfl hmem' hrsp' hkeep' hrdi' hdv
      (by rw [hpc1, show k + (rs j + 13) + 3 = k + (rs j + 16) by omega]) (r := rr)
      ⟨[], by rw [List.append_nil, hbe]⟩ fun st3 B3 hpc3 hsv3 _ ↦ ?_
    have kc : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (hsv3 r hr).trans (kp r (by cases r <;> simp_all [calleeSaved, lRegs]))
    obtain ⟨S3, x3, hx3, rfl, hmem3, hsame3⟩ := hjmp
    have hm3 := match_n (m0 := m0) B3.rsp
    refine B3.jump hdk (Sh.sl_in hp (by omega) (by decide)) hx3 ((nEnv_wf V) (B3.kept P)) hm3 rfl hmem3
      (hsame3 .rsp (by simp))
      (by rw [hpc3, Sh.sl_len (by omega), show k + (rs j + 16) + 2 = k + (rs j + 18) by omega])
      fun st4 B4 hm4 _ hpc4 ↦ ?_
    have k4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (kept_of_same hm3 hm4 hsame3 (by cases r <;> simp_all [calleeSaved, lRegs])).trans (kc r hr)
    refine inc st4 ⟨by rw [hbt]; exact B4, (k4 sh.rT (rT_saved sh)).trans L.rT, (k4 .rbp rfl).trans L.rbp⟩
      ((k4 .r12 rfl).trans L.r12) ((k4 .r13 rfl).trans L.r13) ((k4 sh.rB (rB_saved sh)).trans L.rB)
      ((k4 .r15 rfl).trans L.r15) (by rw [hpc4]; exact hp.label l9)

include hsh hp hdk hfree hSf V P hB in
/-- **Row `j`'s chunks**, from its head's branch: their buffers given back. -/
theorem chunks_spec {j : Nat} (hj : j < sh.K) (st : MachineState)
    (I : Inv sh rt S σ bl m0 mp (nRow m0 j) st) (h14 : st.data.regs.get64 sh.rB = cpJ m0 j)
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (ncJ m0 j))
    (hpc : st.pc = if ncJ m0 j = 0 then Host.addrOf (k + (rs j + 19)) else Host.addrOf (k + (rs j + 5))) :
    Eventually (step1 Host.exe) (LoopDone sh rt S σ bl m0 mp k j) st := by
  obtain ⟨hlen, -, l13, -, -, hsetup, -⟩ := hsh.rows j hj
  by_cases hz : ncJ m0 j = 0
  · simp only [hz, ↓reduceIte] at hpc
    refine .done _ ⟨hpc, ?_, h14⟩
    have : nAt m0 j (ncJ m0 j) = nRow m0 j := by
      simp only [nAt, nRow, hz, chunksL, upToL_zero, List.append_nil]
    rw [this]
    exact I
  · simp only [hz, ↓reduceIte] at hpc
    obtain ⟨S', x, hx, rfl, hmem, hsame, h12', h13'⟩ := hsetup
    have hm := I.match_t V P 0
    refine I.tail.jump hdk (Sh.sl_in hp (by omega) (by decide)) hx ((tEnv_wf hsh V) (I.tail.kept P) 0) hm rfl hmem
      (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, sh.rT, .rbp, sh.rB, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm1 hsame hr
    have hn0 : nAt m0 j 0 = nRow m0 j := by simp only [nAt, nRow, chunksL, upToL_zero, List.append_nil]
    exact loop_spec hsh hp hdk hfree hSf V P hB hj _ 0 st1 rfl
      { toInv := ⟨by rw [hn0]; exact B1, (kp sh.rT (by simp)).trans I.rT, (kp .rbp (by simp)).trans I.rbp⟩
        r12 := by
          rw [hm1.regs .r12 _ h12']
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h14]
          show cpJ m0 j + BitVec.ofNat 64 8 = cpJ m0 j + BitVec.ofNat 64 (24 * 0) + BitVec.ofInt 64 8
          rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, Nat.mul_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        r13 := by rw [hm1.regs .r13 _ h13']; rfl
        rB := (kp sh.rB (by simp)).trans h14
        r15 := (kp .r15 (by simp)).trans h15
        il := Nat.pos_of_ne_zero hz } (by rw [hpc1]; exact hp.label l13)

include hsh hp hdk hfree hSf V P hB in
/-- **Row `j`'s head** (`0 < j`): its chunks. -/
theorem head_spec {j : Nat} (hj0 : 0 < j) (hj : j < sh.K) (st : MachineState)
    (I : Inv sh rt S σ bl m0 mp (nRow m0 j) st) (hpc : st.pc = Host.addrOf (k + rs j)) :
    Eventually (step1 Host.exe) (LoopDone sh rt S σ bl m0 mp k j) st := by
  obtain ⟨hlen, -, -, l19, hhead, -⟩ := hsh.rows j hj
  obtain ⟨S', x, hx, rfl, hmem, hsame, h14', h15'⟩ := hhead hj0
  have hfit := hsh.row_fits hj
  have hm := I.match_t V P 0
  have e8 : (tEnv sh m0 st.data 0).load 1 (ro j + 8) 8 = cpJ m0 j := I.rload V P (f := 1) (by omega) 0
  have e16 : (tEnv sh m0 st.data 0).load 1 (ro j + 16) 8 = BitVec.ofNat 64 (ncJ m0 j) :=
    I.rload V P (f := 2) (by omega) 0
  refine I.tail.test hdk (Sh.sl_in hp (by omega) (by decide)) hx ((tEnv_wf hsh V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, sh.rT, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  rw [tz_eval e16 (wordOf_lt8 _ _), Sh.sl_len (by omega)] at hpc1
  refine chunks_spec hsh hp hdk hfree hSf V P hB hj st1
    ⟨B1, (kp sh.rT (by simp)).trans I.rT, (kp .rbp (by simp)).trans I.rbp⟩
    (by rw [hm1.regs sh.rB _ h14']; exact e8) (by rw [hm1.regs .r15 _ h15']; exact e16) ?_
  rw [hpc1]
  by_cases hz : ncJ m0 j = 0
  · simp only [hz, decide_true, ↓reduceIte]
    exact hp.label l19
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]

include hsh hp hdk hfree hSf V P hB in
/-- **The end of row `j`** (`j + 1 < K`, `+19`): its chunks' `Vec`'s buffer given back, on to the
next row. -/
theorem outer_spec {j : Nat} (hj : j + 1 < sh.K) (st : MachineState)
    (hst : LoopDone sh rt S σ bl m0 mp k j st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + rs (j + 1)) ∧
      Inv sh rt S σ bl m0 mp (nRow m0 (j + 1)) st') st := by
  obtain ⟨hlen, -, -, -, -, -, -, -, -, -, hotest⟩ := hsh.rows j (by omega)
  obtain ⟨l24, hocall⟩ := hsh.outers j hj
  obtain ⟨hpc, I, h14⟩ := hst
  have hfit := hsh.row_fits (j := j) (by omega)
  have hrow := rowsL_succ m0.dmem (reg m0 .rdi) j
  have hrs : rs j + 24 = rs (j + 1) := by simp only [rs]; omega
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hotest
  have hm := I.match_t V P 0
  have hcap : (tEnv sh m0 st.data 0).load 1 (ro j) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (ra (reg m0 .rdi) j) 0) :=
    I.rload V P (f := 0) (by omega) 0
  refine I.tail.test hdk (Sh.sl_in hp (by omega) (by decide)) hx ((tEnv_wf hsh V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, sh.rT, .rbp, sh.rB], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv sh rt S σ bl m0 mp (nAt m0 j (ncJ m0 j)) st1 :=
    ⟨B1, (kp sh.rT (by simp)).trans I.rT, (kp .rbp (by simp)).trans I.rbp⟩
  rw [cz_eval hcap (wordOf_lt8 _ _)] at hpc1
  by_cases hz : fieldOf m0.dmem (ra (reg m0 .rdi) j) 0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    refine .done _ ⟨by rw [hpc1, hp.label l24, hrs], ?_⟩
    have : nRow m0 (j + 1) = nAt m0 j (ncJ m0 j) := by
      simp only [nRow, nAt, hrow, vecFree_zero hz, List.append_nil]
    rw [this]
    exact I1
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Sh.sl_len (by omega)] at hpc1
    have hpre : rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++ [cpJ m0 j] <+:
        vecVecsFree sh.K m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz, ← hrow, vecVecsFree_eq]
      exact upToL_prefix _ (by omega)
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB.addrs hpre
    have hn1 : (rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++
        [cpJ m0 j]).length = nRow m0 (j + 1) := by
      simp only [nRow, hrow, vecFree_ne hz]
    rw [hn1] at hbt
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hocall
    refine B1.call V P hdk hSf hfree (Sh.sl_in hp (by omega) (by decide)) hx'
      ((tEnv_wf hsh V) (B1.kept P) _) rfl (I1.match_t V P _) rfl rfl hmem' hrsp' hkeep' hrdi'
      (by show st1.data.regs.get64 sh.rB = b.1; rw [hb1]; exact (kp sh.rB (by simp)).trans h14)
      (by rw [hpc1, show k + (rs j + 19) + 3 = k + (rs j + 22) by omega])
      (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩
      fun st3 B3 hpc3 hsv3 _ ↦ .done _ ⟨?_, ?_, (hsv3 sh.rT (rT_saved sh)).trans I1.rT,
        (hsv3 .rbp rfl).trans I1.rbp⟩
    · rw [hpc3, Sh.sl_len (by omega), show k + (rs j + 22) + 2 = k + rs (j + 1) by simp only [rs]; omega]
    · rw [hbt]
      exact B3

include hsh hp hdk hfree hSf V P hB in
/-- **The end** (the last row's, `j + 1 = K`): its chunks' `Vec`'s buffer given back by a tail call
of `free`, or the return. -/
theorem end_spec {j : Nat} (hj : j + 1 = sh.K) (st : MachineState) (hst : LoopDone sh rt S σ bl m0 mp k j st) :
    Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  obtain ⟨hlen, -, -, -, -, -, -, -, -, -, hetest⟩ := hsh.rows j (by omega)
  obtain ⟨hlen', -, lrt, -, hcall, hret⟩ := hsh.ends
  have hjK : sh.K - 1 = j := by omega
  simp only [Sh.rt, Sh.tc, hjK] at hlen' lrt hcall hret
  obtain ⟨hpc, I, h14⟩ := hst
  have hfit := hsh.row_fits (j := j) (by omega)
  have hrow : rowsL m0.dmem (reg m0 .rdi) sh.K = rowsL m0.dmem (reg m0 .rdi) j ++
      chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++ vecFree m0.dmem (ra (reg m0 .rdi) j) := by
    rw [← hj]
    exact rowsL_succ _ _ j
  have hall := take_all hB.addrs
  rw [vecVecsFree_eq] at hall
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hetest
  have hm := I.match_t V P 0
  have hcap : (tEnv sh m0 st.data 0).load 1 (ro j) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (ra (reg m0 .rdi) j) 0) :=
    I.rload V P (j := j) (f := 0) (by omega) 0
  refine I.tail.test hdk (Sh.sl_in hp (by omega) (by decide)) hx ((tEnv_wf hsh V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, sh.rT, .rbp, sh.rB], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv sh rt S σ bl m0 mp (nAt m0 j (ncJ m0 j)) st1 :=
    ⟨B1, (kp sh.rT (by simp)).trans I.rT, (kp .rbp (by simp)).trans I.rbp⟩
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
  rw [cz_eval hcap (wordOf_lt8 _ _)] at hpc1
  by_cases hz : fieldOf m0.dmem (ra (reg m0 .rdi) j) 0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hd : bl.take (nAt m0 j (ncJ m0 j)) = bl := by
      rw [show nAt m0 j (ncJ m0 j) = (rowsL m0.dmem (reg m0 .rdi) sh.K).length by
        simp only [nAt, hrow, vecFree_zero hz, List.append_nil]]
      exact hall
    have B1' := B1
    rw [hd] at B1'
    obtain ⟨SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hbpR⟩ := hret
    exact ret_done V P hdk B1' (rest := [(reg m0 .rdi, sh.size), (gotAddr "free", 8)])
      (Sh.sl_in hp (by omega) (by decide)) hxR ((tEnv_wf hsh V) (B1.kept P) 0) (I1.match_t V P 0) hmemR hrspR
      hsvR (hcov hbpR) (by rw [hpc1]; exact hp.label lrt)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Sh.sl_len (by omega)] at hpc1
    have hpre : rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++ [cpJ m0 j] <+:
        vecVecsFree sh.K m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz, vecVecsFree_eq, hrow]
    obtain ⟨b, -, -, hb1, hbt⟩ := take_next hB.addrs hpre
    have hend : bl.take (nAt m0 j (ncJ m0 j)) ++ [b] = bl := by
      rw [← hbt, show (rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++
        [cpJ m0 j]).length = (rowsL m0.dmem (reg m0 .rdi) sh.K).length by simp only [hrow, vecFree_ne hz]]
      exact hall
    obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hbpC, hrdiC⟩ := hcall
    refine free_done V P hdk hSf hfree hend B1 (rest := [(reg m0 .rdi, sh.size), (gotAddr "free", 8)])
      (Sh.sl_in hp (by omega) (by decide)) hxC ((tEnv_wf hsh V) (B1.kept P) 0) (I1.match_t V P 0) hmemC hrspC
      hsvC (hcov hbpC) hrdiC ?_ (by rw [hpc1, show k + (rs j + 19) + 3 = k + (rs j + 22) by omega])
    show st1.data.regs.get64 sh.rB = b.1
    rw [hb1]
    exact (kp sh.rB (by simp)).trans h14

include hsh hp hdk hfree hSf V P hB in
/-- **The rows from the end of row `j`'s chunks on**: each row's end, the next row's head and
chunks, the last row's end. -/
theorem rest_spec : ∀ n j st, sh.K - (j + 1) = n → j < sh.K →
    LoopDone sh rt S σ bl m0 mp k j st → Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  intro n
  induction n with
  | zero =>
    intro j st hn hj hst
    exact end_spec hsh hp hdk hfree hSf V P hB (by omega) st hst
  | succ n ih =>
  intro j st hn hj hst
  exact Eventually.bind (outer_spec hsh hp hdk hfree hSf V P hB (by omega) st hst) fun st2 ⟨hpc2, I2⟩ ↦
    Eventually.bind (head_spec hsh hp hdk hfree hSf V P hB (by omega) (by omega) st2 I2 hpc2) fun st3 h3 ↦
      ih (j + 1) st3 (by omega) (by omega) h3

end

/-! ## The contract -/

section

/-- The drop's precondition from its contract's, its stack `S - 48` for `free`. -/
theorem pre_of {S : Nat} (hS : 48 ≤ S)
    (h : GluePre rt S σ [(reg m0 .rdi, sh.size)] (vecVecsFree sh.K m0.dmem (reg m0 .rdi))
      (vecVecsReads sh.K m0.dmem (reg m0 .rdi)) bl m0) :
    Pre tF rt (S - 48) σ (tObj sh m0) bl m0 := by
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

/-- **A drop of `K` `Vec<Vec<T>>`s meets its contract**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 48` bytes of stack. -/
theorem drop_spec (hsh : sh.Ok) (hp : Placed sh.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 48 ≤ S) :
    GlueSpec sh.entry sh.size (FieldsOk 24 sh.K) (vecVecsFree sh.K) (vecVecsReads sh.K) rt S := by
  intro σ bl m0 ⟨hok, hpre⟩
  have V := pre_of (by omega) hpre
  have hB : BlOk sh m0 bl :=
    ⟨hpre.2.2.2.2.1, hok, fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2, hpre.2.2.2.2.2.2.2.2⟩
  have hSf : Sf ≤ S - 48 := by omega
  have eSS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  have hpos := hsh.pos
  have hfit := hsh.fits
  obtain ⟨hlen, l0, -, hent, -, -⟩ := hsh.ends
  obtain ⟨-, -, -, l19, -⟩ := hsh.rows 0 hpos
  rw [hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done tF rt (S - 48) σ bl m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost⟩
  -- The prologue (`0` to `11`): the pushes, the value in `rT`, row `0`'s head.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrT1, hrbp1, h14', h15'⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm tF m0, (reg m0 .rdi, sh.size)] (fun _ ↦ 0) 0
  have hW8 := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) tObj_mem
    (tWithin (o := 8) (n := 8) V (by omega) (by decide)) (by decide)
  have hW16 := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) tObj_mem
    (tWithin (o := 16) (n := 8) V (by omega) (by decide)) (by decide)
  have hT : Within (reg m0 .rdi) sh.size (reg m0 .rdi) sh.size := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hTa := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) tObj_mem hT (by omega)
  have hwf : env0.WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h), V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 sh.eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, sh.size)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e8 : env0.load 1 8 8 = cpJ m0 0 := by
    show _ = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 (8 * 1)) 8)
    rw [add_add_ofNat]
    exact LibcWitness.load_of_wordAt ⟨hW8.1.1, rfl⟩
  have e16 : env0.load 1 16 8 = BitVec.ofNat 64 (ncJ m0 0) := by
    show _ = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 (8 * 2)) 8)
    rw [add_add_ofNat]
    exact LibcWitness.load_of_wordAt ⟨hW16.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (tz 16) (sh.lEnd 0)) (Host.addrOf (k + 0 + (sh.sl 0 11).length)) st)
    (Sh.sl_in hp (by omega) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv sh rt (S - 48) σ bl m0 st1.data (nRow m0 0) st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩,
      by rw [hm1.regs sh.rT _ hrT1]; exact BitVec.add_zero _, by rw [hm1.regs .rbp _ hrbp1]; rfl⟩
  simp only [PcOk] at hpc1
  rw [tz_eval e16 (wordOf_lt8 _ _), Sh.sl_len (by omega)] at hpc1
  refine Eventually.bind (chunks_spec hsh hp hdk hfree hSf V P hB (j := 0) hpos st1 I0
    (by rw [hm1.regs sh.rB _ h14']; exact e8) (by rw [hm1.regs .r15 _ h15']; exact e16) ?_)
    fun st2 h2 ↦ rest_spec hsh hp hdk hfree hSf V P hB _ 0 st2 rfl hpos h2
  rw [hpc1]
  by_cases hz : ncJ m0 0 = 0
  · simp only [hz, decide_true, ↓reduceIte]
    exact hp.label l19
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show k + 0 + 11 = k + (rs 0 + 5) by unfold rs; omega]

/-- **A drop of one `Vec<Vec<T>>` meets its contract** (`drop_spec`, `K = 1`). -/
theorem drop_spec_one (hsh : sh.Ok) (hK : sh.K = 1) (hp : Placed sh.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) :
    GlueSpec sh.entry sh.size VecOk vecVecFree vecVecReads rt S := by
  have h := drop_spec hsh hp hdk hfree hS
  rw [hK] at h
  have hok : FieldsOk 24 1 = VecOk := funext fun d ↦ funext fun a ↦ propext (fieldsOk_one d a)
  have hfr : vecVecsFree 1 = vecVecFree := funext fun d ↦ funext fun a ↦ vecVecsFree_one d a
  have hrd : vecVecsReads 1 = vecVecReads := funext fun d ↦ funext fun a ↦ vecVecsReads_one d a
  rwa [hok, hfr, hrd] at h

end

/-! ## The three drops -/

/-- **`drop_glue::<Vec<Vec<MaybeUninit<F64>>>>` meets `VecVecDropSpec`**, placed at `k`, using
`free`'s contract with `Sf ≤ S - 48` bytes of stack. -/
theorem vecVecDrop_spec (hp : Placed ProverX64V3Clmul.Field.Gf264F64Vec.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : VecVecDropSpec rt S :=
  drop_spec_one (sh := vv1) vv1_ok rfl hp hdk hfree hS

/-- **`drop_glue::<(Vec<Vec<F64>>, Vec<Vec<F64>>)>` meets `VecVec2DropSpec`.** -/
theorem vecVec2Drop_spec (hp : Placed ProverX64V3Clmul.Field.Gf264F64Vec2.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : VecVec2DropSpec rt S :=
  drop_spec (sh := vv2) vv2_ok hp hdk hfree hS

/-- **`drop_glue::<[Vec<Vec<F192>>; 3]>` meets `VecVec3DropSpec`.** -/
theorem vecVec3Drop_spec (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Vec3.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : VecVec3DropSpec rt S :=
  drop_spec (sh := vv3) vv3_ok hp hdk hfree hS

end

#guard_axioms drop_spec
#guard_axioms vecVecDrop_spec
#guard_axioms vecVec2Drop_spec
#guard_axioms vecVec3Drop_spec

end ProverX64V3Clmul.DropGlue.VecVec
