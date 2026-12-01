module

public import X86.Pilot.TfBRec

/-!
# `transform_block`: the next chunk, or the return

From 150 (`At150`): walk `w150` to the loop head at turn `j + 1` or, after the last chunk, the return (`ret150`):
the block `tic` of all `r` layers by `tic_split` (the top `g` layers' output, then each chunk's), the digests every
chunk's.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash
open X86.Code.F.Transform_block_d4d1c2fa X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The block at the end, from every chunk's final words. -/
theorem T_of_done {m : MachineData} (hpre : Pre m) {d : DataMem} (hd : Done m (cnt m) d) :
    ∀ i < lenOf m, X86.word d (blkAt m i) = T m i := by
  intro i hi
  have hsub := hpre.sub
  have hs1 := hsub.2.2.2.2
  have hgr : gOf m ≤ rOf m := Nat.min_le_left _ _
  have hk : i / subOf m < cnt m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm, ← hsub.2.1]; exact hi)
  have h := hd.fin (i / subOf m) hk (i % subOf m) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod' i (subOf m)] at h
  rw [h]
  have key := tic_split (tw m) hpre.nn1 (rOf m - gOf m) (gOf m) (layOf m) (idxOf m)
    (fun i => X86.word m.dmem (blkAt m i)) i (by
      show i < subOf m * cnt m
      rw [← hsub.2.1]; exact hi)
  rw [show gOf m + (rOf m - gOf m) = rOf m by omega] at key
  unfold T
  rw [key]
  rfl

/-- **The next chunk or the return.** -/
theorem ret150 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState}
    (hA : At150 k m j st) : Eventually (stepX) (fun st' => At135 k m (j + 1) st' ∨ Ret m st') st := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, -, -, -⟩ := hpre.bm
  have hk0 : Kept m.dmem st.data.dmem := hA.mem.cf.kept
  have hwf : (EF k 0 m st.data).WF := ef_wf hpre hk0 k 0
  have hm : Match (EF k 0 m st.data) S150 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w150_c with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  have hsub := hpre.sub
  have hc8 := cnt8 m
  have hj := hA.lt
  have wv : ∀ o v', (o, v') ∈ fw135 m → (Sym.load 0 o 8).eval (EF k 0 m st.data) = v' := fun o v' h => by
    have := List.all_eq_true.mp (fw135_in m) _ h
    simp only [decide_eq_true_eq] at this
    exact (ef_load hpre hk0 this.2).trans (hA.fw _ h)
  have L96 : (Sym.load 0 96 8).eval (EF k 0 m st.data) = BitVec.ofNat 64 (cnt m) := wv _ _ (by simp [fw135])
  have L88 : (Sym.load 0 88 8).eval (EF k 0 m st.data) = BitVec.ofNat 64 (8 * subOf m) := wv _ _ (by simp [fw135])
  have L56 : (Sym.load 0 56 8).eval (EF k 0 m st.data) = BitVec.ofNat 64 (32 * rowsC m) :=
    wv _ _ (by simp [fw135])
  have hc' : ∀ b, CmpOp.apply .ult .W64 (st.data.regs.get64 .r15) ((Sym.load 0 96 8).eval (EF k 0 m st.data)) = b →
      (b = true ↔ j + 1 < cnt m) := fun b hb => by
    rw [hA.r15, L96] at hb
    subst hb
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
    rw [toN (by omega), toN (by omega)]
  refine walk_then hp w150 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hlt : j + 1 < cnt m := (hc' true hc.1).mp rfl
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf c7
    have hkp : ∀ q ∈ [Reg64.rbx, .r12], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (keeps_reg c1 hq)
    refine ⟨hpc1, hA.big, hA.r1, hlt, (hm1.regs _ _ c2).trans (eval_ptr rfl 40), (hkp _ (by simp)).trans hA.rbx,
      (hm1.regs _ _ c3).trans hA.rbp, (hm1.regs _ _ c4).trans hA.r15, (hkp _ (by simp)).trans hA.r12, ?_, ?_,
      by rw [hd]; exact hA.fw, ⟨⟨by rw [hd]; exact hA.mem.cf.words, hm1.df.trans hA.mem.cf.df,
        by rw [hd]; exact hA.mem.cf.kept⟩, by rw [hd]; exact hA.mem.f, by rw [hd]; exact hA.mem.lv⟩,
      by rw [hd]; exact hA.done⟩
    · simp only [reg]
      rw [hm1.regs _ _ c5]
      show BinOp.apply .add .W64 ((Sym.load 0 88 8).eval (EF k 0 m st.data)) (st.data.regs.get64 .r13) = _
      rw [addE, L88, show st.data.regs.get64 .r13 = _ from hA.r13]
      unfold blkAt
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      have e : (j + 1) * subOf m = j * subOf m + subOf m := by rw [Nat.add_mul, Nat.one_mul]
      congr 2
      omega
    · simp only [reg]
      rw [hm1.regs _ _ c6]
      show BinOp.apply .add .W64 ((Sym.load 0 56 8).eval (EF k 0 m st.data)) (st.data.regs.get64 .r14) = _
      rw [addE, L56, show st.data.regs.get64 .r14 = _ from hA.r14, BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      have e : (j + 1) * rowsC m = j * rowsC m + rowsC m := by rw [Nat.add_mul, Nat.one_mul]
      congr 2
      omega
  · have hlast : j + 1 = cnt m := by
      have := hc' false hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf c10
    have hcf := hA.mem.cf
    obtain ⟨w128, hW⟩ := wuncons hcf.words
    obtain ⟨w136, hW⟩ := wuncons hW
    obtain ⟨w144, hW⟩ := wuncons hW
    obtain ⟨w152, hW⟩ := wuncons hW
    obtain ⟨w160, hW⟩ := wuncons hW
    obtain ⟨w168, hW⟩ := wuncons hW
    obtain ⟨w176, -⟩ := wuncons hW
    have hcs : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = m.regs.get64 q :=
      exit_saved hm1 rfl (rM.of_kept hk0) c9 (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, w128⟩
        · exact ⟨by decide, w136⟩
        · exact ⟨by decide, w144⟩
        · exact ⟨by decide, w152⟩
        · exact ⟨by decide, w160⟩
        · exact ⟨by decide, w168⟩) fun q hq hn => by
        exfalso
        apply hn
        have h := calleeSaved_mem hq
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hdone : Done m (cnt m) st1.data.dmem := by rw [hd, ← hlast]; exact hA.done
    have hrc : cnt m * rowsC m = 2 ^ rOf m := by
      unfold rowsC cnt; rw [← Nat.pow_add]; congr 1; have := Nat.min_le_left (rOf m) 3; unfold gOf; omega
    refine ⟨exit_ret (r := 0) rfl (rM.of_kept hk0) (o := 176) (by omega) w176 hpc1,
      exit_rsp hm1 rfl c8 (bm_add m 8 184 rfl), T_of_done hpre hdone, fun i hi q hq => hdone.dig i
        (by rw [hrc]; exact hi) q hq, by rw [hd]; exact hA.mem.f, by rw [hd]; exact hA.mem.lv, hcs,
      by rw [hd]; exact hcf.kept, hm1.df.trans hcf.df⟩

end

end

end X86.Pilot.TfB
