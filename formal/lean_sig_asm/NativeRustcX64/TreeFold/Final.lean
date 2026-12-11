module

public import NativeRustcX64.TreeFold.Loop
public import NativeRustcX64.Callees

/-!
# `tree_fold` on x86-64 (the contract)

**`tree_fold_spec`**: rustc's `scheme::tree_fold`, placed anywhere in the program, meets its contract
(`TreeFoldPre`, `TreeFoldPost`) given the shared functions' contracts (`Callees`): the prologue
(`prologue_spec`), the loop (`loop_spec`), and the epilogue `b7`, which writes the root and returns.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

public section

variable [Host] {k : Nat}

theorem lbl_entry (hp : Placed code k) :
    Labels.label entryLabel = Host.addrOf (k + b0Offset) := hp.label entry_at

omit [Host] in
theorem length_digestsOfMem (d : DataMem) (p : BitVec 64) (n : Nat) :
    (digestsOfMem d p n).length = n := by
  simp [digestsOfMem]

omit [Host] in
theorem fr_add {m0 : MachineData} (g : Geo m0) {i : Nat} (hi : i < 8) :
    fr m0 + BitVec.ofNat 64 (592 + i) = rspOf m0 + BitVec.ofNat 64 i := by
  have hf := fr_toNat g
  have := g.s8
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
  omega

/-- **The epilogue** writes the root and returns. -/
theorem b7_spec (hp : Placed code k) {m0 m : MachineData} (hpre : TreeFoldPre m0)
    (hinv : Inv m0 (nOf m0) (nOf m0)
      (foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)) m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TreeFoldPost m0 st.data)
      ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have g := geo_of hpre
  have hf := fr_toNat g
  have hpre' := hpre
  obtain ⟨-, -, hstk, -, hmo, hno, -⟩ := hpre'
  have hk := hinv.kept
  have hmapF : Mapped m.dmem (fr m0) 600 := fun i hi => hk _ (mapped_frame hpre i hi)
  have hFnw : (fr m0).toNat + 600 ≤ 2 ^ 64 := by have := g.s8; have := g.s; omega
  have hFO : Apart (fr m0) 600 (oAt m0) 18 := by
    unfold Apart; have := g.ost; have := g.s; omega
  let env : Env := Env.ofMachine m [(fr m0, 600), (oAt m0, 18)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmapF, hFnw⟩, ⟨fun i hi => hk _ (hmo i hi), hno⟩, trivial⟩
    (List.pairwise_pair.mpr hFO)
  have hb0r : env.regions[0]? = some (fr m0, 600) := rfl
  have hb1r : env.regions[1]? = some (oAt m0, 18) := rfl
  have hmem : env.mem0 = m.dmem := rfl
  have hbase0 : env.base 0 = fr m0 := rfl
  have hm : Match env exitS m := by
    refine match_ofMachine (m := m) (regions := [(fr m0, 600), (oAt m0, 18)])
      (sregions := [600, 18]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.load 0 64 8, 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨hinv.rsp, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    show env.load 0 64 8 = oAt m0 + BitVec.ofInt 64 0
    exact (load_of_wordAt (by rw [hbase0, hmem]; exact hinv.outP)).trans (BitVec.add_zero _).symm
  refine exec_then (hb7 hp) run_b7 hwf (fun _ h => nomatch h) hm fun st hm1 hpc1 => ?_
  have hmem0 : ∀ w ∈ (after b7 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 18 := b7_mem
  have hWr : ∀ p, Written env (after b7 exitS) p →
      (oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 18 :=
    fun p hw => written_in (m := m) (rs := [(fr m0, 600), (oAt m0, 18)]) (r := 1) hb1r hmem0 hw
  rw [after_eq run_b7] at hmem0 hWr
  have hsame1 := hm1.sameOutside hwf
  have hkst : Kept m.dmem st.data.dmem := hm1.kept hwf
  have hwrite : ∀ {o n : Nat} {v : Sym}, o + n ≤ 18 →
      (∀ i < n, findWrite 1 (o + i) (after b7 exitS).mem = some (v, i)) →
      BytesAt st.data.dmem (oAt m0 + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
    fun hle hw => by
      rw [after_eq run_b7] at hw
      exact hm1.bytesAt_write hb1r hle hw
  have Cb : bytesOf m.dmem (fr m0 + 24#64) 18 =
      foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0) := by
    have := bytesOf_of_bytesAt hinv.curB
    rwa [hinv.curlen] at this
  have hcl := hinv.curlen
  have lc : ∀ {off n : Nat}, n ≤ 8 → off + n ≤ 18 →
      fr m0 + 24#64 + BitVec.ofNat 64 off = fr m0 + BitVec.ofNat 64 (24 + off) →
      (List.range n).map (byteOf (env.load 0 (24 + off) n)) =
        ((foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)).drop off).take n := by
    intro off n hn hle hoff
    rw [map_byteOf_load' env hn, hmem, hbase0]
    exact slice_eq Cb hoff hle
  have l24 : (List.range 8).map (byteOf (env.load 0 24 8)) =
      ((foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)).drop 0).take 8 :=
    lc (off := 0) (n := 8) (by decide) (by decide)
      (addr_eq (a := fr m0) (c := 24) (d := 0) (e := 24) (by decide))
  have l32 : (List.range 8).map (byteOf (env.load 0 32 8)) =
      ((foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)).drop 8).take 8 :=
    lc (off := 8) (n := 8) (by decide) (by decide)
      (addr_eq (a := fr m0) (c := 24) (d := 8) (e := 32) (by decide))
  have l40 : (List.range 2).map (byteOf (env.load 0 40 2)) =
      ((foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)).drop 16).take 2 :=
    lc (off := 16) (n := 2) (by decide) (by decide)
      (addr_eq (a := fr m0) (c := 24) (d := 16) (e := 40) (by decide))
  have q0 := hwrite (o := 0) (n := 8) (v := .load 0 24 8) (by decide) b7_c0
  have q8 := hwrite (o := 8) (n := 8) (v := .load 0 32 8) (by decide) b7_c8
  have q16 := hwrite (o := 16) (n := 2) (v := tz16 (.load 0 40 2)) (by decide) b7_c16
  rw [show (List.range 8).map (byteOf (Sym.eval env (.load 0 24 8))) =
    ((foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)).drop 0).take 8 from l24] at q0
  rw [show (List.range 8).map (byteOf (Sym.eval env (.load 0 32 8))) =
    ((foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)).drop 8).take 8 from l32] at q8
  rw [show (List.range 2).map (byteOf (Sym.eval env (tz16 (.load 0 40 2)))) =
    ((foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0)).drop 16).take 2 from by
    rw [← l40]
    apply List.map_congr_left
    intro t ht
    exact byteOf_tz16 _ (List.mem_range.mp ht)] at q16
  rw [show oAt m0 + BitVec.ofNat 64 0 = oAt m0 from BitVec.add_zero _] at q0
  have hout := bytesAt_three (a := oAt m0) hcl q0 q8 rfl q16 rfl
  -- the return address
  have hmapR : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := hstk.2.2 (1264 + i) (by show 1264 + i < 1264 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 treeFoldStack + BitVec.ofNat 64 (1264 + i) =
      rspOf m0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      have := g.s8; have := g.s
      have hb := stackBelow_add (m := m0) (n := treeFoldStack) g.s
      have e0 : (rspOf m0 - BitVec.ofNat 64 treeFoldStack).toNat =
        (stackBelow m0 treeFoldStack).toNat := rfl
      have hu : treeFoldStack = 1264 := rfl
      rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
      omega] at this
  have hsameE : ∀ i < 8, m.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := fun i hi =>
    same_of_apart g hinv.same (a := rspOf m0) (n := 8) (Or.inr le_rfl) g.s8 hi
  have hret : retOf m0 = Int64.ofBitVec (env.load 0 592 8) := by
    have h1 := loadInt_of_get? m0.dmem (rspOf m0) 8
      (fun i => (m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)).getD 0) (fun i hi => by
        have := hmapR i hi
        revert this
        cases h : m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) with
        | none => simp
        | some v => intro _; rfl)
    rw [retOf, h1, Option.getD_some]
    unfold Env.load
    congr 3
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [hbase0, show fr m0 + BitVec.ofNat 64 (592 + i) = rspOf m0 + BitVec.ofNat 64 i from fr_add g hi']
    rw [hmem, hsameE i hi']
  refine Eventually.done _ ⟨?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc1
    rw [hpc1, hret]
  · refine (hm1.regs .rsp (.ptr 0 600) rfl).trans ?_
    show fr m0 + BitVec.ofInt 64 600 = _
    apply BitVec.eq_of_toNat_eq
    have := g.s8
    rw [show BitVec.ofInt 64 600 = BitVec.ofNat 64 600 from rfl]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have e : Sphincs.treeFold (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) =
        foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0) := by
      rw [treeFold_eq, show (pathOf m0).length = nOf m0 from length_digestsOfMem ..]
    refine ⟨?_, ?_, ?_⟩
    · show BytesAt st.data.dmem (oAt m0) (Sphincs.treeFold (seedOf m0) (keyOf m0) (leafOf m0)
        (pathOf m0))
      rw [e]; exact hout
    · intro p hp
      have h1 : ¬Written env _ p := fun hw => hp (Or.inl (by
        have := hWr p hw
        rw [inRange_iff (show (reg m0 .rdi).toNat + 18 ≤ 2 ^ 64 from g.o)]; exact this))
      rw [hsame1 p h1]
      exact hinv.same p fun hs => hp (Or.inr hs)
    · refine ⟨fun r hr => ?_, fun p hp => hkst p (hinv.kept p hp)⟩
      cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · refine (hm1.regs .rbx (.load 0 544 8) rfl).trans ?_
        exact load_of_wordAt (by rw [hbase0, hmem]; exact hinv.pushes (544, .rbx) (List.mem_cons_self))
      · refine (hm1.regs .rbp (.load 0 584 8) rfl).trans ?_
        exact load_of_wordAt (by rw [hbase0, hmem]; exact hinv.pushes (584, .rbp) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      · refine (hm1.regs .r12 (.load 0 552 8) rfl).trans ?_
        exact load_of_wordAt (by rw [hbase0, hmem]; exact hinv.pushes (552, .r12) (List.mem_cons_of_mem _ List.mem_cons_self))
      · refine (hm1.regs .r13 (.load 0 560 8) rfl).trans ?_
        exact load_of_wordAt (by rw [hbase0, hmem]; exact hinv.pushes (560, .r13) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · refine (hm1.regs .r14 (.load 0 568 8) rfl).trans ?_
        exact load_of_wordAt (by rw [hbase0, hmem]; exact hinv.pushes (568, .r14) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · refine (hm1.regs .r15 (.load 0 576 8) rfl).trans ?_
        exact load_of_wordAt (by rw [hbase0, hmem]; exact hinv.pushes (576, .r15) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- **`tree_fold` meets its contract.** -/
theorem tree_fold_spec (hp : Placed code k) (hc : Callees) :
    Spec (Labels.label entryLabel) TreeFoldPre TreeFoldPost := by
  intro m0 hpre
  have g := geo_of hpre
  rw [lbl_entry hp]
  refine Eventually.bind (prologue_spec hp hpre) fun st ⟨hpc, hinv⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (loop_spec hp hc hpre (z := 0) (by have := g.n1; omega) hinv) fun st ⟨hpc, hinv'⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact b7_spec hp hpre hinv'

end

end NativeRustcX64.TreeFold

namespace NativeRustcX64

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

public theorem Sphincs.TreeFold.code_noZmmsDf : Sphincs.TreeFold.code.all noZmmsDf = true := by
  decide +kernel

/-- **`tree_fold` meets its contract and keeps `zmms` and `df`**, from the shared functions' contracts
in `stripZmmsDfHost h`. -/
public theorem TreeFold.tree_fold_spec_keep [h : Host] {k : Nat}
    (hp : Placed Sphincs.TreeFold.code k) (hc : @Callees (stripZmmsDfHost h)) :
    Spec (label NativeRustcX64.Sphincs.TreeFold.entryLabel) TreeFoldPre (KeepsZmmsDf TreeFoldPost) := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hs := @TreeFold.tree_fold_spec (stripZmmsDfHost h) k
    (hp.toStripZmmsDf Sphincs.TreeFold.code_noZmmsDf) hc
  rw [hL] at hs
  exact hs.keepZmmsDf

end NativeRustcX64
