module

public import ProverAsm.Bus.X64.Products.Drop.Slice
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrSplitEqSplitEq

/-!
# `drop_glue::<SplitEq>` meets its contract (x86-64)

`core::ptr::drop_glue::<SplitEq>` (`Bus.GkrSplitEqSplitEq`, `.Lfunc_begin391`) frees the buffers of
the `SplitEq`'s three `Vec`s, `lo`, `hi` and `lo8`, at `0`, `24` and `48` of the value at RDI. It
pushes RBX (`tF`), keeps the value there, and for each `Vec` `j` tests its capacity
(`cmpq $0, 24j(%rbx)`) and, unless it is zero, calls `free` on its buffer (`movq 24j+8(%rbx), %rdi`);
the last buffer it frees by a tail call (`popq %rbx; jmpq *free`), else it returns.

The blocks, run by the symbolic executor and checked by the kernel (`chk`): the entry (directives
`0` to `4`, the push and the first test), the calls (`5`, `10`), the tests (`7`, `12`, each from its
label), the tail call (`15`) and the return (`18`). The run on `Shim.Drop.Run`'s frame kit: the
invariant `Inv`, a `Vec`'s call (`call_spec`), a test (`test_spec`), and `dropSplitEq_spec`.
-/

namespace ProverAsm.Bus.X64.Products.Drop.SplitEq

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End ProverX64V3Clmul.DropGlue
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz upToL_zero vecFree_zero vecFree_ne wordOf_lt8 take_next
  take_all bytes_of_wordAt cz_eval kept_of_same)
open ProverAsm.Bus.X64.Products.Drop.Slice (vecL vecL_succ fieldOf_off)

@[expose] public section

/-- The function's code. -/
abbrev code : List Directive := ProverX64V3Clmul.Bus.GkrSplitEqSplitEq.code

/-- The frame: one push, RBX at `8`. -/
abbrev tF : Fr := ⟨8, 0, [(.rbx, 8)]⟩

/-- The `n` directives of the code from `a`. -/
def sl (a n : Nat) : List Directive := (code.drop a).take n

/-- The entry: region 0 the frame, region 1 the `SplitEq`, at RDI. -/
def eS : SState := init [24, 64] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]

/-- After the push: region 1 the `SplitEq`, at RBX, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [24, 64, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- The callee-saved registers the function does not push. -/
abbrev kRegs : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- `Vec` `j`'s call of `free`: its first directive. -/
def callAt : Nat → Nat | 0 => 5 | _ => 10

/-- `Vec` `j`'s test (`0 < j`): its label's directive. -/
def testAt : Nat → Nat | 1 => 7 | _ => 12

/-- Where `Vec` `j`'s test goes when its capacity is zero. -/
def nxt : Nat → Label | 0 => ".LGkrSplitEqSplitEq_2" | 1 => ".LGkrSplitEqSplitEq_4" | _ => ".LGkrSplitEqSplitEq_5"

/-- **The blocks' runs.** -/
abbrev Chk : Prop :=
  code.length = 21 ∧ code[0]? = some (.label ProverX64V3Clmul.Bus.GkrSplitEqSplitEq.entryLabel) ∧ code[7]? = some (.label (nxt 0)) ∧
  code[12]? = some (.label (nxt 1)) ∧ code[18]? = some (.label (nxt 2)) ∧
  Runs (sl 0 5) eS (fun S' x ↦ x = .cond (cz 0) (nxt 0) ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ ∀ r ∈ kRegs, S'.reg r = some (.reg r)) ∧
  (∀ j < 2, Runs (sl (callAt j) 2) tS fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.load 1 (24 * j + 8) 8)) ∧
  (∀ j < 3, 0 < j → Runs (sl (testAt j) 3) tS fun S' x ↦ x = .cond (cz (24 * j)) (nxt j) ∧ S'.mem = [] ∧
    Same [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] tS S') ∧
  Runs (sl 15 3) tS (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ (∀ r ∈ kRegs, S'.reg r = some (.reg r)) ∧
    S'.reg .rdi = some (.load 1 56 8)) ∧
  Runs (sl 18 3) tS (fun S' x ↦ x = .ret (.load 0 (tF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ ∀ r ∈ kRegs, S'.reg r = some (.reg r))

end

public section

theorem chk : Chk := by and_intros <;> decide +kernel

theorem sl_len {a n : Nat} (h : a + n ≤ 21) : (sl a n).length = n := by
  simp only [sl, List.length_take, List.length_drop, chk.1]
  omega

theorem sl_in [Host] {k a n : Nat} (hp : Placed code k) (h : a + n ≤ 21) (hn : 0 < n) :
    (sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sl a n).IsInfixAt code a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

end

/-! ## The run -/

@[expose] public section

/-- The value, the drop's one object. -/
abbrev tObj (m0 : MachineData) : List Blk := [(reg m0 .rdi, 64)]

/-- The environment after the push: the frame, the value and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (reg m0 .rdi, 64), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- `Vec` `j` of the value. -/
abbrev vecA (m0 : MachineData) (j : Nat) : BitVec 64 := reg m0 .rdi + BitVec.ofNat 64 (24 * j)

/-- The number of blocks given back before `Vec` `j`. -/
abbrev nF (m0 : MachineData) (j : Nat) : Nat := (vecL m0.dmem (reg m0 .rdi) j).length

/-- **The run's invariant**: `Tail` with the blocks before `Vec` `j` given back, RBX the value, the
callee-saved registers it does not push kept. -/
structure Inv [Host] (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (j : Nat)
    (st : MachineState) : Prop where
  tail : Tail tF rt S σ bl m0 mp (bl.take (nF m0 j)) st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  regs : ∀ r ∈ kRegs, st.data.regs.get64 r = m0.regs.get64 r

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData} {bl : List Blk}

section
variable (V : Pre tF rt S σ (tObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
include V

omit V [Host] in
theorem tObj_mem : (reg m0 .rdi, 64) ∈ tObj m0 := List.mem_singleton_self _

theorem got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

theorem tWithin {o n : Nat} (h : o + n ≤ 64) (hn : 0 < n) :
    ProverX64V3Clmul.Shim.Drop.Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) 64 :=
  within_add (V.obj _ tObj_mem).2.1 h hn

/-- The environment after the push is well formed. -/
theorem tEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) (ret : BitVec 64) : (tEnv m0 m ret).WF := by
  have hW : ProverX64V3Clmul.Shim.Drop.Within (reg m0 .rdi) 64 (reg m0 .rdi) 64 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := V.area_obj (st := ⟨m, 0⟩) hk tObj_mem hW (by simp)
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
    exact V.apart_og tObj_mem hW (by simp)

omit V in
theorem match_t {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 .rbx = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv m0 m ret) tS m := by
  have hm := match_ofMachine (m := m) (regions := [frm tF m0, (reg m0 .rdi, 64), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [24, 64, 8])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using hg i hi

section
variable {j : Nat} {st : MachineState}

include P in
theorem Inv.match_t (I : Inv rt S σ bl m0 mp j st) (ret : BitVec 64) : Match (tEnv m0 st.data ret) tS st.data :=
  SplitEq.match_t I.tail.rsp I.rbx (fun i hi ↦ (I.tail.get_got V P hi).trans ((got0 V) i hi)) ret

include P in
/-- Field `f` of `Vec` `j` at a state of the run: its entry value. -/
theorem Inv.load (I : Inv rt S σ bl m0 mp j st) {i f : Nat} (hf : 24 * i + 8 * f + 8 ≤ 64) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 (24 * i + 8 * f) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0 i) f) := by
  have hW := (tWithin V) hf (by decide)
  rw [fieldOf_off]
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P tObj_mem hW⟩
  exact (V.area_obj (I.tail.kept P) tObj_mem hW (by decide)).1.1

end
end

omit [Host] in
theorem kRegs_saved {r : Reg64} (hr : r ∈ kRegs) : calleeSaved r = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

section
variable (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre tF rt S σ (tObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
  (hB : bl.map (·.1) = vecL m0.dmem (reg m0 .rdi) 3)

omit [Host] in
/-- The addresses before `Vec` `j`'s buffer, and it, are a prefix of the value's. -/
theorem pre_prefix {d : DataMem} {a : BitVec 64} {j : Nat} (hj : j < 3) :
    vecL d a j ++ vecFree d (a + BitVec.ofNat 64 (24 * j)) <+: vecL d a 3 := by
  rw [← vecL_succ]
  exact ProverX64V3Clmul.DropGlue.RowSet.upToL_prefix _ (by omega)

include hp hdk hfree hSf V P hB in
/-- **`Vec` `j`'s call** (`j < 2`), after its test: its buffer given back, if any, at the next test. -/
theorem call_spec {j : Nat} (hj : j < 2) (st : MachineState) (I : Inv rt S σ bl m0 mp j st)
    (hpc : st.pc = if fieldOf m0.dmem (vecA m0 j) 0 = 0 then Kraken.label! (nxt j)
      else Host.addrOf (k + callAt j)) {R : MachineState → Prop}
    (cont : ∀ st', Inv rt S σ bl m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + (callAt j + 2)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlab : Kraken.label! (nxt j) = Host.addrOf (k + (callAt j + 2)) := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hp.label chk.2.2.1
    · exact hp.label chk.2.2.2.1
  have hcl : callAt j + 2 ≤ 21 := by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide
  have hvl := vecL_succ m0.dmem (reg m0 .rdi) j
  by_cases hz : fieldOf m0.dmem (vecA m0 j) 0 = 0
  · simp only [hz, ↓reduceIte] at hpc
    have hn : nF m0 (j + 1) = nF m0 j := by simp only [nF, hvl, vecFree_zero hz, List.append_nil]
    exact cont st { I with tail := by rw [hn]; exact I.tail } (hpc.trans hlab)
  · simp only [hz, ↓reduceIte] at hpc
    have hpre := pre_prefix (d := m0.dmem) (a := reg m0 .rdi) (show j < 3 by omega)
    rw [vecFree_ne hz] at hpre
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB hpre
    have hn1 : (vecL m0.dmem (reg m0 .rdi) j ++ [ptrOf m0.dmem (vecA m0 j) 1]).length = nF m0 (j + 1) := by
      simp only [nF, hvl, vecFree_ne hz]
    rw [hn1] at hbt
    obtain ⟨S', x, hx, rfl, hmem, hrsp, hkeep, hrdi⟩ := chk.2.2.2.2.2.2.1 j hj
    have hm := I.match_t V P (Host.addrOf (k + callAt j + (sl (callAt j) 2).length)).toBitVec
    have hdv : (Sym.load 1 (24 * j + 8) 8).eval
        (tEnv m0 st.data (Host.addrOf (k + callAt j + (sl (callAt j) 2).length)).toBitVec) = b.1 := by
      rw [hb1, show 24 * j + 8 = 24 * j + 8 * 1 by rfl]
      exact I.load V P (by omega) _
    refine I.tail.call V P hdk hSf hfree (sl_in hp hcl (by decide)) hx ((tEnv_wf V) (I.tail.kept P) _) rfl hm rfl
      rfl hmem hrsp hkeep hrdi hdv hpc (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩
      fun st3 B3 hpc3 hsv3 _ ↦ cont st3 ⟨by rw [hbt]; exact B3, (hsv3.1 .rbx rfl).trans I.rbx,
        fun r hr ↦ (hsv3.1 r (kRegs_saved hr)).trans (I.regs r hr)⟩ ?_
    rw [hpc3, sl_len hcl, Nat.add_assoc]

include hp hdk V P in
/-- **`Vec` `j`'s test** (`0 < j < 3`), from its label. -/
theorem test_spec {j : Nat} (hj : j < 3) (hj0 : 0 < j) (st : MachineState) (I : Inv rt S σ bl m0 mp j st)
    (hpc : st.pc = Host.addrOf (k + testAt j)) {R : MachineState → Prop}
    (cont : ∀ st', Inv rt S σ bl m0 mp j st' → st'.pc = (if fieldOf m0.dmem (vecA m0 j) 0 = 0 then
      Kraken.label! (nxt j) else Host.addrOf (k + (testAt j + 3))) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have htl : testAt j + 3 ≤ 21 := by rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> decide
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := chk.2.2.2.2.2.2.2.1 j hj hj0
  have hm := I.match_t V P 0
  have hcap : (tEnv m0 st.data 0).load 1 (24 * j) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0 j) 0) :=
    I.load V P (f := 0) (by omega) 0
  refine I.tail.test hdk (sl_in hp htl (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ cont st1 ⟨B1, ?_, ?_⟩ ?_
  · exact (kept_of_same hm hm1 hsame (by simp)).trans I.rbx
  · intro r hr
    refine (kept_of_same hm hm1 hsame ?_).trans (I.regs r hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [hpc1, cz_eval hcap (wordOf_lt8 _ _), sl_len htl]
    by_cases hz : fieldOf m0.dmem (vecA m0 j) 0 = 0 <;> simp [hz, Nat.add_assoc]

omit [Host] in
/-- `Cover`: RBX pushed, the others kept. -/
theorem cover {st : MachineState} {Sx : SState} (hregs : ∀ r ∈ kRegs, st.data.regs.get64 r = m0.regs.get64 r)
    (hx : ∀ r ∈ kRegs, Sx.reg r = some (.reg r)) : Cover tF m0 st Sx :=
  Cover.of fun r hr ↦ by
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inr ⟨hregs _ (by simp), hx _ (by simp)⟩

end

/-- The drop's precondition from its contract's, its stack `S - 16` for `free`. -/
theorem pre_of {S : Nat} (hS : 16 ≤ S)
    (h : GluePre rt S σ (tObj m0) (vecL m0.dmem (reg m0 .rdi) 3) [] bl m0) :
    Pre tF rt (S - 16) σ (tObj m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - 16 + tF.P + 8 = S := by show S - 16 + 8 + 8 = S; omega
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

/-- **`drop_glue::<SplitEq>` meets its contract**, the `Callees` field `dropSplitEq`, placed at `k`,
using `free`'s contract with `Sf ≤ S - 16` bytes of stack. -/
theorem dropSplitEq_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) :
    GlueSpec dropSplitEqLabel 64 (fun _ _ ↦ True) splitEqFree (fun _ _ ↦ []) rt S := by
  rintro σ bl m0 ⟨-, hpre⟩
  have V := pre_of (by omega) hpre
  have hB : bl.map (·.1) = vecL m0.dmem (reg m0 .rdi) 3 := hpre.2.2.2.2.1
  have hSf : Sf ≤ S - 16 := by omega
  have eSS : S - 16 + tF.P + 8 = S := by show S - 16 + 8 + 8 = S; omega
  obtain ⟨hlen, l0, l7, l12, l18, hent, -, -, htail, hret⟩ := chk
  rw [show Kraken.label! dropSplitEqLabel = Host.addrOf (k + 0) from hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done tF rt (S - 16) σ bl m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost⟩
  -- The entry (`0` to `4`): the push, the value in RBX, `lo`'s test.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrbx1, hk1⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm tF m0, (reg m0 .rdi, 64)] (fun _ ↦ 0) 0
  have hT : ProverX64V3Clmul.Shim.Drop.Within (reg m0 .rdi) 64 (reg m0 .rdi) 64 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hTa := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) tObj_mem hT (by simp)
  have hwf : env0.WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (fun _ h ↦ h), V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 64)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e0 : env0.load 1 0 8 = BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0 0) 0) := by
    have hW := tWithin (o := 0) (n := 8) V (by decide) (by decide)
    have hW' := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) tObj_mem hW (by simp)
    rw [fieldOf_off]
    exact LibcWitness.load_of_wordAt ⟨hW'.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (cz 0) (nxt 0)) (Host.addrOf (k + 0 + (sl 0 5).length)) st)
    (sl_in hp (by decide) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv rt (S - 16) σ bl m0 st1.data 0 st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _⟩,
      by rw [hm1.regs .rbx _ hrbx1]; exact BitVec.add_zero _, fun r hr ↦ by rw [hm1.regs r _ (hk1 r hr)]; rfl⟩
  simp only [PcOk] at hpc1
  rw [cz_eval e0 (wordOf_lt8 _ _), sl_len (by decide)] at hpc1
  -- `lo`'s call, `hi`'s test and call, `lo8`'s test.
  refine call_spec hp hdk hfree hSf V P hB (j := 0) (by decide) st1 I0
    (by rw [hpc1]; by_cases hz : fieldOf m0.dmem (vecA m0 0) 0 = 0 <;> simp [hz, callAt]) fun st2 I2 hpc2 ↦ ?_
  refine test_spec hp hdk V P (j := 1) (by decide) (by decide) st2 I2 hpc2 fun st3 I3 hpc3 ↦ ?_
  refine call_spec hp hdk hfree hSf V P hB (j := 1) (by decide) st3 I3 hpc3 fun st4 I4 hpc4 ↦ ?_
  refine test_spec hp hdk V P (j := 2) (by decide) (by decide) st4 I4 hpc4 fun st5 I5 hpc5 ↦ ?_
  have hvl := vecL_succ m0.dmem (reg m0 .rdi) 2
  have hall := take_all hB
  by_cases hz : fieldOf m0.dmem (vecA m0 2) 0 = 0
  · -- `lo8` has no buffer: the return.
    simp only [hz, ↓reduceIte] at hpc5
    have hd : bl.take (nF m0 2) = bl := by
      rw [show nF m0 2 = (vecL m0.dmem (reg m0 .rdi) 3).length by
        simp only [nF, hvl, vecFree_zero hz, List.append_nil]]
      exact hall
    have B5 := I5.tail
    rw [hd] at B5
    obtain ⟨SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hkR⟩ := hret
    exact ret_done V P hdk B5 (rest := [(reg m0 .rdi, 64), (gotAddr "free", 8)]) (sl_in hp (by decide) (by decide))
      hxR ((tEnv_wf V) (B5.kept P) 0) (I5.match_t V P 0) hmemR hrspR hsvR (cover I5.regs hkR)
      (by rw [hpc5]; exact hp.label l18)
  · -- `lo8`'s buffer, by the tail call.
    simp only [hz, ↓reduceIte] at hpc5
    have hpre := pre_prefix (d := m0.dmem) (a := reg m0 .rdi) (show 2 < 3 by decide)
    rw [vecFree_ne hz] at hpre
    obtain ⟨b, -, -, hb1, hbt⟩ := take_next hB hpre
    have hend : bl.take (nF m0 2) ++ [b] = bl := by
      rw [← hbt, show (vecL m0.dmem (reg m0 .rdi) 2 ++ [ptrOf m0.dmem (vecA m0 2) 1]).length =
        (vecL m0.dmem (reg m0 .rdi) 3).length by simp only [hvl, vecFree_ne hz]]
      exact hall
    obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hkC, hrdiC⟩ := htail
    refine free_done V P hdk hSf hfree hend I5.tail (rest := [(reg m0 .rdi, 64), (gotAddr "free", 8)])
      (sl_in hp (by decide) (by decide)) hxC ((tEnv_wf V) (I5.tail.kept P) 0) (I5.match_t V P 0) hmemC hrspC
      hsvC (cover I5.regs hkC) hrdiC ?_ hpc5
    rw [hb1, show (56 : Nat) = 24 * 2 + 8 * 1 by rfl]
    exact I5.load V P (by decide) 0

end

#guard_axioms dropSplitEq_spec

end ProverAsm.Bus.X64.Products.Drop.SplitEq
