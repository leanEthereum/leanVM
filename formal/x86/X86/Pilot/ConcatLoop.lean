module

public import X86.Pilot.ConcatAlloc

/-!
# `concat`: the copy loop's invariants

`AtL`: the copy loop's head after `j` slices, the block holding `concat` of them; `AtT`: the length update after slice
`j`, the block holding `concat` of `j + 1`. `fromB`: the block after the allocation reaches `AtL` at `0`. What the
function writes misses the array of slices and every nonempty slice (`src_notOut`, `slice_notOut`).
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- A byte the caller had, outside the registry, the stack and the red zone, is not one the function writes. -/
theorem notOut {m : MachineData} {b : BitVec 64} {d : DataMem} (hb : Blk m b d) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome) (h1 : ¬InRange base size q) (h2 : ¬InRange (W 96 m) (stack + 96) q)
    (h3 : ¬InRange (Zc m) 40 q) : ¬Out m b q := by
  rintro (h | h | h | h)
  · by_cases hT : T m = 0
    · unfold InRange at h
      rw [hT] at h
      omega
    · exact RustAlloc.not_fresh (hb.nz hT).2.2.1 hq h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem src_notOut {m : MachineData} (hpre : Pre m) {b : BitVec 64} {d : DataMem} (hb : Blk m b d) {x : Nat}
    (hx : x < 16 * nOf m) : ¬Out m b (srcOf m + BitVec.ofNat 64 x) := by
  have w0 := hpre.stk.wNw
  refine notOut hb (hpre.aMap x hx) (not_inRange_of_apart hpre.aG hpre.aNw base_nw hx)
    (not_inRange_of_apart (hpre.aW.mono (Nat.le_refl _) (by omega)) hpre.aNw (w0.mono (by omega)) hx)
    (not_inRange_of_apart (hpre.aZ.mono (Nat.le_refl _) (by omega)) hpre.aNw (hpre.zNw.mono (by omega)) hx)

theorem slice_notOut {m : MachineData} (hpre : Pre m) {b : BitVec 64} {d : DataMem} (hb : Blk m b d) {j : Nat}
    (hj : j < nOf m) (hl : lenAt m.dmem (srcOf m) j ≠ 0) {x : Nat} (hx : x < 16 * lenAt m.dmem (srcOf m) j) :
    ¬Out m b (ptrAt m.dmem (srcOf m) j + BitVec.ofNat 64 x) := by
  have w0 := hpre.stk.wNw
  have h := hpre.sl j hj hl
  exact notOut hb (h.map x hx) (not_inRange_of_apart h.g h.nw base_nw hx)
    (not_inRange_of_apart (h.w.mono (Nat.le_refl _) (by omega)) h.nw (w0.mono (by omega)) hx)
    (not_inRange_of_apart (h.z.mono (Nat.le_refl _) (by omega)) h.nw (hpre.zNw.mono (by omega)) hx)

/-- Slice reference `j`'s words, kept. -/
theorem ref_word {m : MachineData} (hpre : Pre m) {b : BitVec 64} {d : DataMem} (hb : Blk m b d) {j : Nat}
    (hj : j < nOf m) (hf : SameOutside m.dmem d (Out m b)) {o : Nat} (ho : o ≤ 8) :
    word d (srcOf m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
      word m.dmem (srcOf m + BitVec.ofNat 64 (16 * j + o)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine hf.word fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact src_notOut hpre hb (by omega)

theorem Blk.registry {m : MachineData} {b : BitVec 64} {d : DataMem} (hb : Blk m b d) :
    ∀ i < size, ¬InRange b (16 * T m) (base + BitVec.ofNat 64 i) := by
  intro i hi h
  by_cases hT : T m = 0
  · unfold InRange at h
    rw [hT] at h
    omega
  · obtain ⟨-, -, hF, -⟩ := hb.nz hT
    exact not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi h

variable [XHostV]

/-- The copy loop's head after `j` slices. -/
structure AtL (k : Nat) (m : MachineData) (b : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 75)
  jl : j < nOf m
  rsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8
  rax : st.data.regs.get64 .rax = b
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (pre m.dmem (srcOf m) j)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (T m)
  r14 : st.data.regs.get64 .r14 = srcOf m + BitVec.ofNat 64 (16 * nOf m)
  r15 : st.data.regs.get64 .r15 = srcOf m + BitVec.ofNat 64 (16 * j)
  w16 : word st.data.dmem (R 96 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (T m)
  w24 : word st.data.dmem (R 96 m + BitVec.ofNat 64 24) = b
  w40 : word st.data.dmem (R 96 m + BitVec.ofNat 64 40) = outOf m
  cf : CallFrame m (R 96 m) (ws m) st.data
  blk : Blk m b st.data.dmem
  cp : bytesOf st.data.dmem b (16 * pre m.dmem (srcOf m) j) = concat m.dmem (srcOf m) j
  fr : SameOutside m.dmem st.data.dmem (Out m b)

/-- The length update after slice `j`. -/
structure AtT (k : Nat) (m : MachineData) (b : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  jl : j < nOf m
  rsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8
  rax : st.data.regs.get64 .rax = b
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (pre m.dmem (srcOf m) j)
  r13 : st.data.regs.get64 .r13 = lenWord m.dmem (srcOf m) j
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (T m)
  r14 : st.data.regs.get64 .r14 = srcOf m + BitVec.ofNat 64 (16 * nOf m)
  r15 : st.data.regs.get64 .r15 = srcOf m + BitVec.ofNat 64 (16 * j)
  w16 : word st.data.dmem (R 96 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (T m)
  w24 : word st.data.dmem (R 96 m + BitVec.ofNat 64 24) = b
  w40 : word st.data.dmem (R 96 m + BitVec.ofNat 64 40) = outOf m
  cf : CallFrame m (R 96 m) (ws m) st.data
  blk : Blk m b st.data.dmem
  cp : bytesOf st.data.dmem b (16 * pre m.dmem (srcOf m) (j + 1)) = concat m.dmem (srcOf m) (j + 1)
  fr : SameOutside m.dmem st.data.dmem (Out m b)

/-- **From the block after the allocation** to the copy loop's head. -/
theorem fromB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : BitVec 64} {st : MachineState}
    (hB : AtB k m b st) : Eventually (stepX) (AtL k m b 0) st := by
  have hs := hpre.stk
  have hRG := hs.frameG
  have hRn := hs.frame.2
  have hRm : Mapped st.data.dmem (R 96 m) 104 := hs.frame.1.of_kept hB.cf.kept
  let E := Env.ofMachine st.data [(R 96 m, 104)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with kb bp sp r14 w16 w24 w40 ww rg
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, _, hpc⟩ => .done _ ?_, trivial⟩
  dsimp only at hm1 hpc
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (R 96 m) 96) := frame96 hpre hm1 hwf ww rfl (by decide)
  have hW1 : ∀ o, o + 8 ≤ 104 → word st1.data.dmem (R 96 m + BitVec.ofNat 64 o) =
      (loadSym wB.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [rg]; rfl) rfl ho
  have hX : ∀ i < size, ¬InRange (R 96 m) 96 (base + BitVec.ofNat 64 i) := fun i hi h =>
    not_inRange_of_apart (hRG.symm.mono (Nat.le_refl _) (by omega)) base_nw (hRn.mono (by omega)) hi h
  refine ⟨hpc, hpre.n1, by reg_auto [], (reg_all hm1 kb (q := .rax) (by simp)).trans hB.rax, by reg_auto [pre],
    (reg_all hm1 kb (q := .r12) (by simp)).trans hB.r12, ?_, ?_, ?_, ?_, ?_,
    CallFrame.walk1 hB.cf hm1 hwf ww (r := 0) rfl rfl rfl, hB.blk.keep hf hX (hm1.kept hwf), ?_,
    (hB.fr.trans hf).mono fun q hq => hq.elim id fun h => .inr (.inr (.inl (hs.inW h)))⟩
  · rw [reg_of hm1 r14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r14) = _
    rw [hB.r15, hB.r14]
    rfl
  · rw [(reg_all hm1 kb (q := .r15) (by simp)).trans hB.r15, Nat.mul_zero, BitVec.add_zero]
  · rw [hW1 16 (by decide), w16]
    exact hB.r12
  · rw [hW1 24 (by decide), w24]
    exact hB.rax
  · rw [hW1 40 (by decide), w40]
    show E.load 0 40 8 = _
    rw [load_eq (r := 0) rfl hRm (by decide)]
    exact hB.w40
  · simp only [pre, Nat.mul_zero, bytesOf, concat, List.range_zero, List.map_nil, List.flatten_nil]

end

end

end X86.Pilot.Concat
