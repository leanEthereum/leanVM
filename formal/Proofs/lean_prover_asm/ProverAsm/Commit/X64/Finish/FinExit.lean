module

public import ProverAsm.Commit.X64.Finish.FinFacts
public import ProverAsm.Runtime.Bytes

/-!
# `MerkleBuilder::finish`: the tail call of `drop_in_place::<Progress>`

`ftail_done`: at `drop_in_place::<Progress>`'s label, with the frame popped, the result written
(the nodes' `Vec` at `np'`, the cut, the leaf count), the nodes' buffer `np'` live and holding the
tree's nodes, the builder's other words as at the entry: `drop_in_place::<Progress>`'s contract
(`DropSpec`) on the builder's `progress` takes the machine to `finish`'s return with `FinishPost`.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle LeanVM.Protocol.KeccakHash
open ProverAsm.Bus.X64 (UsizeAt.of_eq bytes_of_usizeAt)

set_option Elab.async false

@[expose] public section

/-- The blocks `drop_in_place::<Progress>` frees, as `finish`'s builder holds them. -/
abbrev fDrop (st : Builder) (up : BitVec 64) (ups : List (BitVec 64)) (f : BitVec 64) (nf : Nat) :
    List (BitVec 64 × Nat) :=
  dropBlocks up ups (unitCount st) f nf

theorem getD_of_lt {l : List (BitVec 64)} {j : Nat} (hj : j < l.length) : l.getD j 0 = l[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by
  simp only [off]; rw [addr_add]

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}

/-- The memory of a state `finish` reached, as the leaves leave it. -/
abbrev FSame (S : Nat) (σ0 : RtState) (st : Builder) (np : BitVec 64) (m0 m1 : MachineData) : Prop :=
  SameOutside m0.dmem m1.dmem (fun a =>
    scratch m0 S a ∨ InRange (reg m0 .rdi) 40 a ∨ OutF σ0 S 64 m0 (Xf st np) a ∨ Unm m0 a)

/-- A byte `finish` only reads, not the result's, is as at the entry. -/
theorem fkept (h : FinishPre rt S lanes σ0 st np up ups fp m0) {m1 : MachineData}
    (hso : FSame S σ0 st np m0 m1) {a : BitVec 64} (ha : MineF σ0 S m0 (Xf st np) a)
    (hq : ¬InRange (reg m0 .rdi) 40 a) : m1.dmem.get? a = m0.dmem.get? a :=
  hso a fun hr => by
    rcases hr with hr | hr | hr | hr
    · exact ha.2.2.1 (scratch_ret hr)
    · exact hq hr
    · exact ha.not_out (fpre_rt h) hr
    · exact ha.not_unm hr

/-- A region of `fRs` apart from the result is not the result's. -/
theorem not_q (h : FinishPre rt S lanes σ0 st np up ups fp m0) {b : BitVec 64} {n : Nat}
    (hr : (b, n) ∈ fRs m0 st np up ups fp) (hap : Apart (reg m0 .rdi) 40 b n) {i : Nat} (hi : i < n) :
    ¬InRange (reg m0 .rdi) 40 (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hnw, -⟩, -⟩ := fRs_off h hr
  obtain ⟨⟨hnwq, -⟩, -⟩ := fRs_off h (r := (reg m0 .rdi, cutTreeBytes)) List.mem_cons_self
  exact not_inRange_of_apart hnw hnwq (apart_symm hap) hi

/-- A word of the builder, as at the entry. -/
theorem fusize_p (h : FinishPre rt S lanes σ0 st np up ups fp m0) {m1 : MachineData}
    (hso : FSame S σ0 st np m0 m1) {o v : Nat} (ho : o + 8 ≤ 328)
    (hu : UsizeAt m0.dmem (off (reg m0 .rsi) o) v) : UsizeAt m1.dmem (off (reg m0 .rsi) o) v :=
  UsizeAt.of_eq hu fun i hi => by
    rw [off, addr_add]
    exact fkept h hso (p_mine h (by omega))
      (not_q h (b := reg m0 .rsi) (n := 328) (by simp [builderRegions])
        ((fRs_pw h).1 (reg m0 .rsi, builderBytes) (by simp [builderRegions])) (by omega))

/-- The counters' outer box's bytes are data memory. -/
theorem up_mapped (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    Mapped m0.dmem up (16 * ups.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, hups, -⟩ := fpre_b h
  intro i hi
  have hj : i / 16 < ups.length := by omega
  obtain ⟨h1, h2, -⟩ := hups (i / 16) hj
  have hb : ∀ {x : Nat}, UsizeAt m0.dmem (off up (16 * (i / 16) + 8 * (i % 16 / 8))) x →
      (m0.dmem.get? (up + BitVec.ofNat 64 i)).isSome := by
    intro x hx
    have := bytes_of_usizeAt hx (i % 8) (by omega)
    rw [off, addr_add, show 16 * (i / 16) + 8 * (i % 16 / 8) + i % 8 = i by omega] at this
    rw [this]; rfl
  by_cases ht : i % 16 < 8
  · exact hb (by rwa [show i % 16 / 8 = 0 by omega, Nat.mul_zero, Nat.add_zero])
  · exact hb (by rwa [show i % 16 / 8 = 1 by omega, Nat.mul_one])

/-- A level's counters' bytes are data memory. -/
theorem lvl_mapped (h : FinishPre rt S lanes σ0 st np up ups fp m0) {j : Nat} (hj : j < ups.length) :
    Mapped m0.dmem (ups.getD j 0) (8 * unitCount st j) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, hups, -⟩ := fpre_b h
  obtain ⟨-, -, hu⟩ := hups j hj
  intro i hi
  have := bytes_of_usizeAt (hu (i / 8) (by omega)) (i % 8) (by omega)
  rw [off, addr_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  rw [getD_of_lt hj, this]; rfl

omit [Host] in
/-- The blocks after the nodes' buffer, the three kinds. -/
theorem mem_tail2 {f : BitVec 64} {nf : Nat} {b : BitVec 64 × Nat}
    (hb : b ∈ (up, 16 * ups.length) ::
      (((List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ [(f, nf)])) :
    b = (up, 16 * ups.length) ∨ (∃ j < ups.length, b = (ups.getD j 0, 8 * unitCount st j)) ∨
      b = (f, nf) := by
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hb
  rcases hb with rfl | ⟨j, hj, rfl⟩ | rfl | hb
  · exact .inl rfl
  · exact .inr (.inl ⟨j, hj, rfl⟩)
  · exact .inr (.inr rfl)
  · exact absurd hb (List.not_mem_nil)

omit [Host] in
theorem fDrop_eq (f : BitVec 64) (nf : Nat) :
    fDrop st up ups f nf = (up, 16 * ups.length) ::
      (((List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ [(f, nf)]) := rfl

omit [Host] in
theorem bR_eq (p : BitVec 64) (f : BitVec 64) (nf : Nat) :
    builderRegions p np up ups (some (f, nf)) st = (p, builderBytes) :: (np, 32 * lenOf st) ::
      fDrop st up ups f nf := by
  simp [builderRegions, fDrop_eq]

omit [Host] in
/-- The flags' words of a builder whose flags are initialized. -/
theorem bAt_some {d : DataMem} {p : BitVec 64} {f : BitVec 64} {nf : Nat}
    (hB : BuilderAt d p lanes st np up ups (some (f, nf))) :
    ProverAsm.Runtime.WordAt d (off p 304) 4 0 ∧ UsizeAt d (off p 288) f.toNat ∧
      UsizeAt d (off p 296) nf ∧ Mapped d f nf := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hB
  exact h

/-- A block `drop_in_place::<Progress>` frees: a region of `fRs` after the nodes' buffer, data memory
at the entry, apart from the result, the builder and the nodes' buffer. -/
theorem dblk (h : FinishPre rt S lanes σ0 st np up ups fp m0) {f : BitVec 64} {nf : Nat}
    (hfp : fp = some (f, nf)) {b : BitVec 64 × Nat} (hb : b ∈ fDrop st up ups f nf) :
    b ∈ fRs m0 st np up ups fp ∧ b ∈ (builderRegions (reg m0 .rsi) np up ups fp st).tail ∧
      Apart np (32 * lenOf st) b.1 b.2 ∧ Apart (reg m0 .rdi) 40 b.1 b.2 ∧
      Apart (reg m0 .rsi) 328 b.1 b.2 ∧ Mapped m0.dmem b.1 b.2 := by
  have hpw := (fpre_regions h).2
  have hB := fpre_b h
  subst hfp
  simp only [fRs, bR_eq, List.pairwise_cons] at hpw
  obtain ⟨hq, hp, hn, -⟩ := hpw
  have hmap : Mapped m0.dmem b.1 b.2 := by
    rcases mem_tail2 hb with rfl | ⟨j, hj, rfl⟩ | rfl
    · exact up_mapped h
    · exact lvl_mapped h hj
    · exact (bAt_some hB).2.2.2
  refine ⟨?_, ?_, hn b hb, hq b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)),
    hp b (List.mem_cons_of_mem _ hb), hmap⟩
  · simp only [fRs, bR_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  · simp only [bR_eq, List.tail_cons]
    exact List.mem_cons_of_mem _ hb

/-- A block `drop_in_place::<Progress>` frees: its bytes are the function's to read. -/
theorem dblk_mine (h : FinishPre rt S lanes σ0 st np up ups fp m0) {f : BitVec 64} {nf : Nat}
    (hfp : fp = some (f, nf)) {b : BitVec 64 × Nat} (hb : b ∈ fDrop st up ups f nf) {i : Nat} (hi : i < b.2) :
    MineF σ0 S m0 (Xf st np) (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hr, -, hX, -, -, hmap⟩ := dblk h hfp hb
  exact fmine h hr hmap (apart_symm hX) hi

/-- The words of a builder's flags, as at the entry. -/
theorem fbytes_p (h : FinishPre rt S lanes σ0 st np up ups fp m0) {m1 : MachineData}
    (hso : FSame S σ0 st np m0 m1) {o : Nat} (ho : o + 8 ≤ 328) :
    ∀ i < 8, m1.dmem.get? (off (reg m0 .rsi) o + BitVec.ofNat 64 i) =
      m0.dmem.get? (off (reg m0 .rsi) o + BitVec.ofNat 64 i) := fun i hi => by
  rw [off, addr_add]
  exact fkept h hso (p_mine h (by omega))
    (not_q h (b := reg m0 .rsi) (n := 328) (by simp [builderRegions])
      ((fRs_pw h).1 (reg m0 .rsi, builderBytes) (by simp [builderRegions])) (by omega))

/-- **`drop_in_place::<Progress>`'s entry state** at the tail call of `finish`. -/
theorem fdpre (h : FinishPre rt S lanes σ0 st np up ups fp m0) {m1 : MachineData}
    (hso : FSame S σ0 st np m0 m1) (hk : KeptRel (RelF σ0 (Xf st np)) m0.dmem m1.dmem) (hrsp : rspOf m1 = rspOf m0)
    (hdf : m1.df = false) {σ1 : RtState} (hσ : RtIn rt σ0 m0 (Xf st np) σ1 m1)
    (hkeep : ∀ b ∈ σ0.live, b ≠ (np, 32 * lenOf st) → b ∈ σ1.live)
    (hrdi : reg m1 .rdi = off (reg m0 .rsi) 272) {f : BitVec 64} {nf : Nat} (hfp : fp = some (f, nf)) :
    DropPre rt S σ1 up ups (unitCount st) f nf m1 := by
  have hrt := fpre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hB := fpre_b h
  have hlen := lenOf_pos hB
  have hBs := bAt_some (hfp ▸ hB)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h272, h280, -, hups, -⟩ := hB
  have hsr : ∀ a, scratchRet m1 S a ↔ scratchRet m0 S a := fun a => by unfold scratchRet; rw [hrsp]
  have hp328 := fRs_off h (r := (reg m0 .rsi, builderBytes)) (by simp [builderRegions])
  -- the region of the `Progress` at `p + 272`
  have hq36 : OffStack m0 S (off (reg m0 .rsi) 272) 36 := by
    obtain ⟨⟨hnw, hap⟩, -⟩ := hp328
    unfold NoWrap at hnw; unfold Apart at hap; simp only [builderBytes] at hnw hap
    refine ⟨NoWrap.shift (n := 328) hnw (by decide) (by decide), ?_⟩
    unfold Apart; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  have hq36m : ∀ i < 36, MineF σ0 S m0 (Xf st np) (off (reg m0 .rsi) 272 + BitVec.ofNat 64 i) :=
    fun i hi => by rw [off, addr_add]; exact p_mine h (by omega)
  have hq36ap : ∀ b ∈ fDrop st up ups f nf, Apart (off (reg m0 .rsi) 272) 36 b.1 b.2 := by
    intro b hb
    have := (dblk h hfp hb).2.2.2.2.1
    obtain ⟨⟨hnw, -⟩, -⟩ := hp328
    unfold NoWrap at hnw; unfold Apart at this ⊢; simp only [builderBytes] at hnw
    rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  dsimp only [DropPre]
  rw [hrdi]
  refine ⟨⟨⟨by rw [hrsp]; exact hS0, by rw [hrsp]; exact hS1, by rw [hrsp]; exact fun i hi => stack_mapped_rt hrt (fun a => xf_off h) hk hi⟩,
      hσ.1, hσ.2.1, fun a ha => hσ.not_stack hrt (fun a => xf_off h) ((hsr a).mp ha), hσ.2.2.1,
      fun l hl i hi ha => hrt.2.2.2.2.2 l hl i hi ((hsr _).mp ha)⟩, hdf, ?_, ?_, ?_, ?_, ?_,
    fun j hj => ?_, fun b hb hb2 => ?_, ⟨fun r hr => ?_, ?_⟩⟩
  · exact fusize_p h hso (by decide) h272
  · rw [off_off]; exact fusize_p h hso (by decide) h280
  · rw [off_off]; exact fusize_p h hso (by decide) hBs.2.1
  · rw [off_off]; exact fusize_p h hso (by decide) hBs.2.2.1
  · rw [off_off]
    exact WordAt.of_agree hBs.1 fun i hi => fbytes_p h hso (o := 304) (by decide) i (by omega)
  · obtain ⟨u0, u8, -⟩ := hups j hj
    have hupm := up_mapped h
    have hne : ∀ o, o + 8 ≤ 16 → ∀ i < 8, m1.dmem.get? (off up (16 * j + o) + BitVec.ofNat 64 i) =
        m0.dmem.get? (off up (16 * j + o) + BitVec.ofNat 64 i) := fun o ho i hi => by
      rw [off, addr_add]
      have hb : (up, 16 * ups.length) ∈ fDrop st up ups f nf := List.mem_cons_self
      exact fkept h hso (up_mine h hupm (by omega))
        (not_q h (dblk h hfp hb).1 (dblk h hfp hb).2.2.2.1 (by omega))
    refine ⟨UsizeAt.of_eq (d := m0.dmem) (by rw [getD_of_lt hj]; exact u0) fun i hi => ?_,
      UsizeAt.of_eq u8 (hne 8 (by decide))⟩
    have := hne 0 (by decide) i hi; rwa [Nat.add_zero] at this
  · obtain ⟨-, htail, hX, -, -, -⟩ := dblk h hfp hb
    refine ⟨hkeep b (fpre_live h b htail hb2) fun he => ?_, fun i hi => hk.getRt (dblk_mine h hfp hb hi).not_relF
      (dblk_mine h hfp hb hi).1⟩
    subst he
    unfold Apart at hX
    simp only at hX
    omega
  · -- each region: off the stack, none of the runtime's, apart from its GOT slots
    have hgap : GotApart r.1 r.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · intro l hl i hi hin
        refine ((fpre_regions h).1 (reg m0 .rsi, builderBytes) (by simp [builderRegions])).2.2
          l hl i hi ?_
        obtain ⟨⟨hnwp, -⟩, -⟩ := hp328
        have hnwq := hq36.1
        unfold NoWrap at hnwp hnwq
        simp only [builderBytes] at hnwp ⊢
        rw [inRange_iff hnwq, off, toNat_add_ofNat _ _ (by omega)] at hin
        rw [inRange_iff hnwp]
        omega
      · exact ((fpre_regions h).1 _ (dblk h hfp hr).1).2.2
    have hmine : ∀ i < r.2, MineF σ0 S m0 (Xf st np) (off r.1 i) ∧ OffStack m0 S r.1 r.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fun i hi => ⟨hq36m i hi, hq36⟩
      · exact fun i hi => ⟨dblk_mine h hfp hr hi, (fRs_off h (dblk h hfp hr).1).1⟩
    by_cases h0 : r.2 = 0
    · refine ⟨?_, fun i hi => absurd hi (by omega), hgap⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨hnw, hap⟩ := hq36; exact ⟨hnw, by unfold Apart at hap ⊢; rw [hrsp]; exact hap⟩
      · obtain ⟨hnw, hap⟩ := (fRs_off h (dblk h hfp hr).1).1
        exact ⟨hnw, by unfold Apart at hap ⊢; rw [hrsp]; exact hap⟩
    · obtain ⟨-, hnw, hap⟩ := hmine 0 (by omega)
      exact ⟨⟨hnw, by unfold Apart at hap ⊢; rw [hrsp]; exact hap⟩,
        fun i hi => hσ.not_mine (hmine i hi).1, hgap⟩
  · -- pairwise apart
    refine List.Pairwise.cons (fun b hb => hq36ap b hb) ?_
    have hpw := (fpre_regions h).2
    subst hfp
    simp only [fRs, bR_eq, List.pairwise_cons] at hpw
    exact hpw.2.2.2

/-- `finish`'s return. -/
def FDone [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (m0 : MachineData) (s : MachineState) : Prop :=
  (s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ FinishPost rt S σ0 st np up ups fp m0 s.data) ∨
    AtStop s

/-- **The tail call of `drop_in_place::<Progress>`** returns with `FinishPost`: at its label, the frame
popped, the result holding the nodes' `Vec` at `np'` (a live block of the nodes' bytes, apart from the
blocks the drop frees and off the stack), the cut and the leaf count. -/
theorem ftail_done (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hdrop : DropSpec rt S)
    {s : MachineState} (hpc : s.pc = Kraken.Labels.label! dropLabel) (hrsp : rspOf s.data = rspOf m0)
    (hret : retOf s.data = retOf m0) (hsv : SavedRel (RelF σ0 (Xf st np)) m0 s.data) (hdf : s.data.df = false)
    (hso : FSame S σ0 st np m0 s.data) {σ1 : RtState} (hσ : RtIn rt σ0 m0 (Xf st np) σ1 s.data)
    (hth : SameThreads σ0 σ1)
    (hkeep : ∀ b ∈ σ0.live, b ≠ (np, 32 * lenOf st) → b ∈ σ1.live)
    {np' : BitVec 64} (hnp : (np', 32 * lenOf st) ∈ σ1.live)
    (hlive : ∀ b ∈ σ1.live, b ∈ σ0.live ∨ b = (np', 32 * lenOf st))
    (hrdi : reg s.data .rdi = off (reg m0 .rsi) 272) {f : BitVec 64} {nf : Nat} (hfp : fp = some (f, nf))
    {t : CutTree} (hf : st.finish = some t)
    (hres : UsizeAt s.data.dmem (reg m0 .rdi) (lenOf st) ∧
      UsizeAt s.data.dmem (off (reg m0 .rdi) 8) np'.toNat ∧
      UsizeAt s.data.dmem (off (reg m0 .rdi) 16) (lenOf st) ∧
      UsizeAt s.data.dmem (off (reg m0 .rdi) 24) st.cut ∧
      UsizeAt s.data.dmem (off (reg m0 .rdi) 32) st.numLeaves)
    (hbytes : BytesAt s.data.dmem np' ((levelsOf t (Nat.log2 t.numLeaves + 1 - t.cut)).flatMap digestBytes))
    (hnw : NoWrap np' (32 * lenOf st)) (h0 : np' ≠ 0) (h8 : np'.toNat % 8 = 0)
    (hstk : ∀ i < 32 * lenOf st, ¬scratchRet m0 S (np' + BitVec.ofNat 64 i))
    (hhand : ∀ i < 32 * lenOf st, σ0.own (np' + BitVec.ofNat 64 i) ∨ Unm m0 (np' + BitVec.ofNat 64 i) ∨
      Xf st np (np' + BitVec.ofNat 64 i))
    (hapD : ∀ x ∈ fDrop st up ups f nf, 0 < x.2 → Apart np' (32 * lenOf st) x.1 x.2) :
    Eventually (step1 Host.exe) (FDone rt S σ0 st np up ups fp m0) s := by
  have hrt := fpre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hB := fpre_b h
  have hlen := lenOf_pos hB
  obtain ⟨hnl, hbt⟩ := nodes_at hB hf
  obtain ⟨htN, htc, -⟩ := finish_parts hf
  have hpre := fdpre h hso hsv.kept hrsp hdf hσ hkeep hrdi hfp
  obtain ⟨d, pc⟩ := s
  simp only at hpc
  subst hpc
  refine Eventually.mono (hdrop σ1 up ups (unitCount st) f nf d hpre) fun s2 hs2 => .inl ?_
  obtain ⟨hpc2, hrsp2, σ2, hpost, hdf2, hsub, hsurv⟩ := hs2
  -- the drop keeps a byte of the result or of the nodes
  have hkeep2 : ∀ a, (d.dmem.get? a).isSome → ¬σ1.own a → ¬scratchRet m0 S a →
      ¬InRegions (fDrop st up ups f nf) a → s2.data.dmem.get? a = d.dmem.get? a := by
    intro a hm ho hs hr
    refine hpost.frame a fun hx => ?_
    rcases hx with hx | hx | hx | hx
    · exact ho hx
    · exact hs (by have := scratch_ret hx; unfold scratchRet at this ⊢; rwa [hrsp] at this)
    · exact hr hx
    · rw [Option.isNone_iff_eq_none.mp hx] at hm; cases hm
  have hnotD : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n →
      (∀ x ∈ fDrop st up ups f nf, 0 < x.2 → Apart b n x.1 x.2) → ∀ i < n,
      ¬InRegions (fDrop st up ups f nf) (b + BitVec.ofNat 64 i) := by
    intro b n hnwb hap i hi ⟨x, hx, hin⟩
    by_cases hx0 : x.2 = 0
    · unfold InRange at hin; omega
    · obtain ⟨⟨hnwx, -⟩, -⟩ := fRs_off h (dblk h hfp hx).1
      exact not_inRange_of_apart hnwb hnwx (hap x hx (by omega)) hi hin
  -- the result's bytes
  obtain ⟨⟨hnwq, -⟩, -⟩ := fRs_off h (r := (reg m0 .rdi, cutTreeBytes)) List.mem_cons_self
  have hq : ∀ i < 40, s2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
      d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
    hkeep2 _ (hsv.kept.getRt (q_mineF h hi).not_relF (q_mineF h hi).1) (hσ.not_mine (q_mineF h hi)) (q_mineF h hi).2.2.1
      (hnotD hnwq (fun x hx _ => (dblk h hfp hx).2.2.2.1) i hi)
  have hqo : ∀ o, o + 8 ≤ 40 → ∀ i < 8, s2.data.dmem.get? (off (reg m0 .rdi) o + BitVec.ofNat 64 i) =
      d.dmem.get? (off (reg m0 .rdi) o + BitVec.ofNat 64 i) := fun o ho i hi => by
    rw [off, addr_add]; exact hq _ (by omega)
  -- the nodes' bytes
  have hsome : ∀ i < 32 * lenOf st, (d.dmem.get? (np' + BitVec.ofNat 64 i)).isSome := fun i hi => by
    have := hbytes i (by rw [length_flatMap_digest]; show i < 32 * (levelsOf t _).length; rw [hnl]; exact hi)
    rw [this]; rfl
  have hn : ∀ i < 32 * lenOf st, s2.data.dmem.get? (np' + BitVec.ofNat 64 i) =
      d.dmem.get? (np' + BitVec.ofNat 64 i) := fun i hi =>
    hkeep2 _ (hsome i hi) (hσ.2.1.1 _ hnp i hi) (hstk i hi) (hnotD hnw hapD i hi)
  -- the nodes' block handed out of the runtime's memory, the unmapped or the old nodes' buffer, none of the
  -- runtime's after the drop
  have hhd : Handed S σ0 σ2 (Xf st np) m0 s2.data np' (32 * lenOf st) := by
    refine ⟨fun i hi => by rw [hn i hi]; exact hsome i hi, hnw, fun i hi => ⟨hhand i hi, fun ho => ?_, hstk i hi⟩⟩
    rcases hpost.owns _ ho with h1 | h1 | h1
    · exact hσ.2.1.1 _ hnp i hi h1
    · have := hsome i hi
      rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
    · exact hnotD hnw hapD i hi h1
  -- the caller's other blocks: `realloc` keeps them, and the drop, as they are apart from its blocks
  have hother : ∀ b ∈ σ0.live, 0 < b.2 → b ∉ (builderRegions (reg m0 .rsi) np up ups fp st).tail →
      b ∈ σ2.live := by
    intro b hb hb0 hbt
    have hne : ∀ x ∈ fDrop st up ups f nf, 0 < x.2 → x ≠ (np, 32 * lenOf st) := fun x hx hx0 e => by
      have := (dblk h hfp hx).2.2.1
      rw [e] at this
      unfold Apart at this
      simp only at this
      omega
    have hb1 := hkeep b hb fun e => hbt (by subst e; simp [builderRegions, lenOf])
    refine hsurv b hb1 hb0 fun x hx hx0 => ?_
    have htl := (dblk h hfp hx).2.1
    exact @List.Pairwise.forall _ _ _ ⟨fun _ _ h => apart_symm h⟩ hσ.2.1.2.1 _ hb1 _
      (hkeep x (fpre_live h x htl hx0) (hne x hx hx0)) fun e => hbt (e ▸ htl)
  refine ⟨hpc2.trans hret, by rw [hrsp2, hrsp], σ2, t, np', hf, ?_, ?_, ?_, 32 * lenOf st,
    hsurv _ hnp (by omega) hapD, by show 32 * (levelsOf t _).length ≤ _; rw [hnl], hhd, hother,
    fun b hb => hlive b (hsub b hb)⟩
  · -- the runtime, across `finish` and the drop
    have hX : ∀ a, Xf st np a → InRegions (builderRegions (reg m0 .rsi) np up ups fp st).tail a :=
      fun a ha => ⟨(np, 32 * lenOf st), by simp [builderRegions], ha⟩
    have h01 : RtPostFree rt S σ0 σ1 (fun a => InRange (reg m0 .rdi) cutTreeBytes a ∨
        InRegions (builderRegions (reg m0 .rsi) np up ups fp st).tail a) m0 d := by
      refine ⟨rtPostFree_saved (G := fun a => InRange (reg m0 .rdi) cutTreeBytes a ∨
        InRegions (builderRegions (reg m0 .rsi) np up ups fp st).tail a) hsv fun a ha => Or.elim ha Or.inl fun ha => Or.inr (Or.inr (hX a ha)), hσ.1, hσ.2.1, hso.mono fun a ha => ?_, fun a ha => ?_, hσ.2.2.1, hth⟩
      · rcases ha with ha | ha | ha | ha
        · exact .inr (.inl ha)
        · exact .inr (.inr (.inl (.inl ha)))
        · rcases out_scratch hrt ha with ha | ha | ha
          · exact .inl ha
          · exact .inr (.inl ha)
          · exact .inr (.inr (.inl (.inr (hX a ha))))
        · exact .inr (.inr (.inr ha))
      · rcases hσ.2.2.2 a ha with ha | ha | ha
        · exact .inl ha
        · exact .inr (.inl ha)
        · exact .inr (.inr (.inr (hX a ha)))
    refine RtPostGive.of_free (Gr := InRegions (builderRegions (reg m0 .rsi) np up ups fp st).tail)
      (RtPostFree.trans_rt h01 hpost hrsp le_rfl
        (fun a ⟨x, hx, hin⟩ => .inr ⟨x, (dblk h hfp hx).2.1, hin⟩) hS0) ?_
    refine KeptRel.trans_rt (R := fun a => σ0.own a ∨ Xf st np a) hsv.kept hpost.keepFree
      (fun a h => h.elim .inl fun h => .inr (hX a h)) fun a h => ?_
    rcases h with ho | hg
    · rcases hσ.2.2.2 a ho with h1 | h1 | h1
      · exact .inl (.inl h1)
      · exact .inr h1
      · exact .inl (.inr (hX a h1))
    · obtain ⟨x, hx, hin⟩ := hg
      exact .inl (.inr ⟨x, (dblk h hfp hx).2.1, hin⟩)
  · -- the runtime owns none of the result: `finish` leaves it the caller's and the drop gives back
    -- only the blocks it frees
    intro a ha ho
    obtain ⟨x, hx, hin⟩ := ha
    rw [List.mem_singleton] at hx
    subst hx
    have hi : (a - reg m0 .rdi).toNat < 40 := hin
    have ha : a = reg m0 .rdi + BitVec.ofNat 64 (a - reg m0 .rdi).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [ha] at ho
    rcases hpost.owns _ ho with h1 | h1 | h1
    · exact hσ.not_mine (q_mineF h hi) h1
    · have hm : (d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (a - reg m0 .rdi).toNat)).isSome :=
        hsv.kept.getRt (q_mineF h hi).not_relF (q_mineF h hi).1
      rw [Option.isNone_iff_eq_none.mp h1] at hm; cases hm
    · exact hnotD hnwq (fun x hx _ => (dblk h hfp hx).2.2.2.1) _ hi h1
  · -- the tree
    obtain ⟨r0, r8, r16, r24, r32⟩ := hres
    refine ⟨⟨lenOf st, UsizeAt.of_eq r0 fun i hi => ?_, UsizeAt.of_eq r8 (hqo 8 (by decide)),
      ?_, ?_, hlen.2, h0, h8⟩, ⟨?_, fun i hi => ?_⟩, ?_, ?_⟩
    · have := hqo 0 (by decide) i hi
      rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · show UsizeAt _ _ (levelsOf t _).length
      rw [hnl]; exact UsizeAt.of_eq r16 (hqo 16 (by decide))
    · show (levelsOf t _).length ≤ _
      rw [hnl]
    · show NoWrap np' (32 * (levelsOf t _).length)
      rw [hnl]; exact hnw
    · have hi' : i < 32 * lenOf st := by
        have hi2 : i < ((levelsOf t (Nat.log2 t.numLeaves + 1 - t.cut)).flatMap digestBytes).length := hi
        rw [length_flatMap_digest, hnl] at hi2
        exact hi2
      rw [hn i hi']
      exact hbytes i hi
    · rw [htc]; exact UsizeAt.of_eq r24 (hqo 24 (by decide))
    · rw [htN]; exact UsizeAt.of_eq r32 (hqo 32 (by decide))

end

end

end ProverAsm.Commit.X64.Finish
