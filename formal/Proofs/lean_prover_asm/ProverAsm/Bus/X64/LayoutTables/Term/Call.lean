module

public import ProverAsm.Bus.X64.LayoutTables.Term.Leaf

/-!
# `col` and `prod`: calls from a leaf

A call from a leaf whose RSP is `F` below the entry's: its scratch stack misses the cut's regions
(`scratch_miss`); `malloc`'s effect (`malloc_eff`) and its block (`newBlk_of_handed`); the effect of
`E::square` or `<E as Mul>::mul` with its result on the frame (`ecall_eff`). An `E` from three words the
cut knows (`esAt_known`), and the words of an `E` a callee wrote (`ofWords_of_esAt`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## An `E` in words -/

/-- **An `E` from its words' bytes**, at offset `o` from `b`. -/
theorem esAt_ofWords {d : DataMem} {b w0 w1 w2 : BitVec 64} {o : Nat} (hnw : NoWrap (b + BitVec.ofNat 64 o) 24)
    (h0 : ∀ i < 8, d.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf w0 i))
    (h1 : ∀ i < 8, d.get? (b + BitVec.ofNat 64 (o + 8 + i)) = some (byteOf w1 i))
    (h2 : ∀ i < 8, d.get? (b + BitVec.ofNat 64 (o + 16 + i)) = some (byteOf w2 i)) :
    EsAt d (b + BitVec.ofNat 64 o) [ofWords w0 w1 w2] := by
  have ha : ∀ j i, b + BitVec.ofNat 64 o + BitVec.ofNat 64 j + BitVec.ofNat 64 i =
      b + BitVec.ofNat 64 (o + j + i) := fun j i => by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  refine esAt_of_limbs hnw fun j => ?_
  match j with
  | ⟨0, _⟩ =>
    refine usizeAt_of_bytes (x := w0) fun i hi => ?_
    rw [ha]
    exact h0 i hi
  | ⟨1, _⟩ =>
    refine usizeAt_of_bytes (x := w1) fun i hi => ?_
    rw [ha]
    exact h1 i hi
  | ⟨2, _⟩ =>
    refine usizeAt_of_bytes (x := w2) fun i hi => ?_
    rw [ha]
    exact h2 i hi

/-- **The words of an `E`** at offset `o` from `b`. -/
theorem ofWords_of_esAt {d : DataMem} {b : BitVec 64} {o : Nat} {y : E} (h : EsAt d (b + BitVec.ofNat 64 o) [y]) :
    ofWords (word d (b + BitVec.ofNat 64 o)) (word d (b + BitVec.ofNat 64 (o + 8)))
      (word d (b + BitVec.ofNat 64 (o + 16))) = y := by
  have hw : ∀ j : Fin 3, word d (b + BitVec.ofNat 64 (o + 8 * j.val)) = (y.limb j).lane.toBitVec := fun j => by
    have := esAt_limb h j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [word_of_usizeAt this, ofNat_toNat]
  have e0 := hw 0
  have e1 := hw 1
  have e2 := hw 2
  simp only [Fin.isValue, Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_one, Nat.mul_one, Fin.val_two] at e0 e1 e2
  rw [e0, e1, e2]
  exact ofWords_limbs y

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 : RtState} {m0 : MachineData} {c B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {p : Nat}

/-- **An `E` the cut knows**: three words of ghosts at offset `o` of region `r`, which the leaf did not
write. -/
theorem esAt_known (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d') {r o a0 a1 a2 : Nat} {b : BitVec 64} {n : Nat}
    (hw0 : ⟨r, o, 8, .var a0⟩ ∈ c.words) (hw1 : ⟨r, o + 8, 8, .var a1⟩ ∈ c.words)
    (hw2 : ⟨r, o + 16, 8, .var a2⟩ ∈ c.words)
    (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) (hn : o + 24 ≤ n)
    (hnone : ∀ i < 24, findWrite r (o + i) Sy.mem = none) :
    EsAt d'.dmem (b + BitVec.ofNat 64 o) [ofWords (g a0) (g a1) (g a2)] := by
  have hnw := hA.wf.noWrap r b n hb
  refine esAt_ofWords (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (known_byte hA hm hw0 hb (by simp only; omega) fun i hi => hnone i (by simp only at hi; omega))
    (known_byte hA hm hw1 hb (by simp only; omega) fun i hi => by
      simp only at hi ⊢; rw [Nat.add_assoc]; exact hnone (8 + i) (by omega))
    (known_byte hA hm hw2 hb (by simp only; omega) fun i hi => by
      simp only at hi ⊢; rw [Nat.add_assoc]; exact hnone (16 + i) (by omega))

/-! ## A callee's scratch stack -/

/-- A frame byte's address. -/
theorem frame_toNat (hpre : TermPre rt S σ0 m0) (hS : F ≤ S) {j : Nat} (hj : j < F + 8) :
    (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - F + j := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]

/-- **A callee's scratch stack misses the cut's regions**, entered `F` below the entry's RSP, when the
regions past the first five are not on the stack. -/
theorem scratch_miss (hpre : TermPre rt S σ0 m0) (hSr : Sr + F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true)
    {d1 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hns : ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (c.envAt k g st.data).regions[r]? = some (b, n))
    {i : Nat} (hi : i < n) : ¬scratch d1 Sr (b + BitVec.ofNat 64 i) := fun h => by
  have hS : F ≤ S := by omega
  obtain ⟨-, hlt, hsr⟩ := callee_out hpre hSr hrsp h
  rcases Nat.lt_or_ge r 5 with h5 | h5
  · rcases reg0_cases hpre hA hc h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
    · rw [frame_toNat hpre hS hi] at hlt
      omega
    · exact (hmine i hi).2.2 hsr
  · exact hns r h5 b n hr i hi hsr

/-! ## The frame's locals -/

/-- **A local is off a callee's stack**: the frame's bytes from offset `8`, a callee entered `F` below
the entry's RSP. -/
theorem frame_offStack (hpre : TermPre rt S σ0 m0) (hSr : Sr + F ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {o n : Nat} (ho : 8 ≤ o) (hn : 0 < n)
    (hon : o + n ≤ F + 8) :
    OffStack d1 Sr (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) n := by
  have hS : F ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  refine ⟨by unfold NoWrap; rw [frame_toNat hpre hS (by omega)]; omega, ?_⟩
  unfold Apart
  rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo, frame_toNat hpre hS (by omega)]
  omega

/-- **A local is data memory** after a leaf. -/
theorem frame_mapped (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true)
    {d1 : MachineData} (hk : Kept st.data.dmem d1.dmem) {o n : Nat} (hon : o + n ≤ F + 8) :
    Mapped d1.dmem (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) n := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk _ (hA.wf.mapped 0 _ _ (kept_frame hA hc) (o + i) (by omega))

/-- **A local is apart from the tables** the entry has apart from its stack. -/
theorem apartTables_frame (hpre : TermPre rt S σ0 m0) (hS : F ≤ S) {ts : List (Label × List UInt8)}
    (hts : Statement.TablesAt m0 S ts) {o : Nat} (ho : o + 24 ≤ F + 8) :
    Statement.ApartTables (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) 24 ts := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  intro t ht
  have hap := (hts t ht).2.1.2.2
  unfold Apart at hap ⊢
  unfold Statement.stackOf at hap
  rw [rsp_sub hS0] at hap
  rw [frame_toNat hpre hS (by omega)]
  omega

/-- **The tables for a callee** entered `F` below the entry's RSP after a leaf that writes the frame or
born regions: the entry's tables, none of them the runtime's. -/
theorem callee_tables (hpre : TermPre rt S σ0 m0) (hSr : Sr + F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk F c = true) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true)
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F) {ts : List (Label × List UInt8)}
    (hts : Statement.TablesAt m0 S ts)
    (hown : ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ0.own (off (Kraken.label! t.1).toBitVec i)) :
    Statement.TablesAt st1.data Sr ts :=
  tablesAt_below hts (stack_facts hpre).1 hSr hrsp fun t ht i hi =>
    mine_leaf hpre (by omega) hA hc hm hw hl
      (mine_of_region hpre (hts t ht).2.1.1 ⟨(hts t ht).2.1.2.1, (hts t ht).2.1.2.2⟩ (hown t ht) hi)

/-! ## `malloc` -/

/-- **A call of `malloc` from a leaf** whose RSP is `F` below the entry's: its effect on the cut's
regions, and the runtime after it. -/
theorem malloc_eff (hpre : TermPre rt S σ0 m0) (hSr : Sr + F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true)
    {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {σ1 σ2 : RtState} (hrt1 : RtOk rt σ0 m0 σ1 d1)
    (hblk : ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬σ1.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hpost : RtPost rt Sr σ1 σ2 (fun _ => False) d1 d2) {clim : List (Nat × Nat × Nat)} :
    CallEff (c.envAt k g st.data) (Out F σ0 S m0) m0 B g' p clim
      (fun a => σ1.own a ∨ scratch d1 Sr a ∨ False ∨ (d1.dmem.get? a).isNone) d1 d2 ∧
    RtOk rt σ0 m0 σ2 d2 := by
  have hS : F ≤ S := by omega
  have hk0 : Kept m0.dmem d1.dmem := hA.kept.trans hk1
  refine ⟨CallEff.of_rtpost hpost hk0 (fun a h => (hrt1.2 a h).imp_left .inl)
      (fun a h => .inl (callee_out hpre hSr hrsp h).1) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    rtAt_of_malloc hk0 hpost hrt1⟩
  rcases h with h | h | h
  · rcases Nat.lt_or_ge r 5 with h5 | h5
    · exact reg0_not_own hpre hS hA hc hrt1 h5 hr hi h
    · exact (hblk r h5 b n hr i hi).1 h
  · exact scratch_miss hpre hSr hA hc hrsp (fun r h5 b n hr i hi => (hblk r h5 b n hr i hi).2) hr hi h
  · exact h

omit [Host] in
/-- **A block `malloc` handed out** is one the call allocated. -/
theorem newBlk_of_handed {σ1 σ2 : RtState} {d1 d2 : MachineData} (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) {b : BitVec 64} {n : Nat}
    (hH : Handed Sr σ1 σ2 (fun _ => False) d1 d2 b n) : NewBlk σ0 m0 σ2 d2 b n :=
  ⟨hH.1, hH.2.1, fun i hi => ⟨by
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hown _ h
    · exact .inr (unm_of_kept hk0 h)
    · exact h.elim, (hH.2.2 i hi).2.1⟩⟩

/-! ## `E::square` and `<E as Mul>::mul` -/

/-- **A call of `E::square` or `<E as Mul>::mul` from a leaf** whose RSP is `F` below the entry's, its
result at the frame's offset `o`: its effect on the cut's regions, and the runtime after it. -/
theorem ecall_eff (hpre : TermPre rt S σ0 m0) (hSr : Sr + F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true)
    {d1 d2 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {o : Nat} (ho : o + 24 ≤ F) (hrdi : reg d1 .rdi = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o)
    {σ : RtState} (hrt1 : RtOk rt σ0 m0 σ d1)
    (hns : ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hsv : Saved d1 d2)
    (hso : SameOutside d1.dmem d2.dmem (fun a => InRange (reg d1 .rdi) 24 a ∨ scratch d1 Sr a)) :
    CallEff (c.envAt k g st.data) (Out F σ0 S m0) m0 B g' p [(0, o, o + 24)] (scratch d1 Sr) d1 d2 ∧
    RtOk rt σ0 m0 σ d2 := by
  have hS : F ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, -, -, -, -, hgo, -⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hb0 := kept_frame (d := st.data) hA hc
  -- the result's bytes are the frame's
  have hfr : ∀ a, InRange (reg d1 .rdi) 24 a → (rspOf m0).toNat - F ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat + 8 ∧ InLim (c.envAt k g st.data) [(0, o, o + 24)] a := fun a ha => by
    rw [hrdi, inRange_iff (by rw [frame_toNat hpre hS (by omega)]; omega), frame_toNat hpre hS (by omega)] at ha
    exact ⟨by omega, by omega, (0, o, o + 24), List.mem_singleton_self _, _, _, hb0,
      by simp only [hlo]; omega, by simp only [hlo]; omega⟩
  have hrt2 : RtOk rt σ0 m0 σ d2 := by
    refine hrt1.frame hso hsv.2 (fun a ha => ?_) fun l hl t ht ha => ?_
    · rcases ha with ha | ha
      · obtain ⟨h1, h2, -⟩ := hfr a ha
        exact frame_not_own hpre hS hrt1 h1 h2
      · obtain ⟨hm', hn'⟩ := stack_ok hpre (callee_out hpre hSr hrsp ha).2.2
        intro ho
        rcases hrt1.2 a ho with h | h
        · exact hn' h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    · rcases ha with ha | ha
      · obtain ⟨h1, h2, -⟩ := hfr _ ha
        exact hgo l hl t ht (frame_stack hpre hS h1 h2)
      · exact hgo l hl t ht (callee_out hpre hSr hrsp ha).2.2
  exact ⟨⟨hso.mono fun a h => h.elim (fun h => .inl (hfr a h).2.2) (fun h => .inr (.inl h)),
      fun a h => .inl (callee_out hpre hSr hrsp h).1,
      fun r b n hr i hi h => scratch_miss hpre hSr hA hc hrsp hns hr hi h, hsv.2, hsv.1⟩, hrt2⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Term
