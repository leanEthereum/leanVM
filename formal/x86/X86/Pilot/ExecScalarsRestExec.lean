module

public import X86.Pilot.ExecScalarsRestTr
public import X86.Pilot.CoordSpec

/-!
# `cpu::execute::execute_scalars`: the `Execution` at the first `free`

From the copy (`CpAt`: the frame's `Mem` and trace headers copied to the result, the trace's bytes by `memcpy`) and the
walk to the first `free` (the result's words 24, 232, 240), the result is the model's final state (`exec0`), its
blocks those of the frame (`ob0`). The headers are moved (`ExecScalarsRestMove`); the blocks' bytes and registry
entries are kept (`ExecScalarsRestTr`); a block of the representation, fresh, is apart from the result's bytes.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.ExecScalarsModel
open X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsFinCopy X86.Pilot.ExecScalarsFinMax
open X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsEKeep

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem HdrMv.vblk {d d' : DataMem} {v v' : BitVec 64} (h : HdrMv d d' v v' 24) (e : Nat) :
    ExecScalarsDec.vblk d' v' e = ExecScalarsDec.vblk d v e := by
  unfold ExecScalarsDec.vblk blkAt
  rw [h.ptr (by decide), h.cap (by decide)]

omit [AllocModel] in
theorem npow2_le (n : Nat) : npow2 n ≤ 2 * n + 1 := by
  unfold npow2
  split
  · omega
  · have h := Nat.log2_self_le (n := n - 1) (by omega)
    rw [Nat.pow_succ]
    omega

/-- A fresh block is apart from the result's bytes. -/
theorem apart_out {m : MachineData} (ho : OutOk m) {a : BitVec 64} {n : Nat}
    (hf : ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = none) (hnw : NoWrap a n) (hn : n ≠ 0) {x k : Nat}
    (hx : x + k ≤ 248) (hk : k ≠ 0) : Apart a n (at' (outP m) x) k := by
  refine apart_of_out hnw (by omega) (by omega) fun i hi h => ?_
  obtain ⟨hj, he⟩ := inRange_eq h
  have hm := ho.map (x + i) (by omega)
  rw [show outP m + BitVec.ofNat 64 (x + i) = at' (outP m) x + BitVec.ofNat 64 i by
    unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], ← he, hf _ hj] at hm
  exact absurd hm (by decide)

variable [XHostV]

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {st0 st : MachineState}

/-- **The `Execution` at the first `free`'s call** `d0`: the copy done, then the walk's three words. -/
theorem exec0 (hX : CpAt GR k m s st0 st) (ho : OutOk m) {d0 : DataMem}
    (hf1 : SameOutside st.data.dmem d0 fun q => WinM m q ∨ InRange (at' (outP m) 24) 8 q ∨
      InRange (at' (outP m) 232) 16 q)
    (hw24 : word d0 (at' (outP m) 24) = BitVec.ofNat 64 (npow2 s.mem.used))
    (hw232 : word d0 (at' (outP m) 232) = BitVec.ofNat 64 s.steps)
    (hw240 : word d0 (at' (outP m) 240) = BitVec.ofNat 64 s.mem.used) :
    ExecAt (ctx m) s d0 (outP m) ∧ outBlocks d0 (outP m) = ob0 st0.data.dmem (Fr m) := by
  have bd := hX.mx.bd
  have hs := bd.stk
  have hr := bd.rep
  generalize reg st0.data .rbp = tp at hr
  have dec := hX.mx.dec
  have hOn := ho.nw
  unfold NoWrap at hOn
  have hS0 : SameOutside st0.data.dmem st.data.dmem (X0 m) := hX.same
  have hD : SameOutside st0.data.dmem d0 (X0 m) := (hS0.trans hf1).mono fun q h => by
    rcases h with h | h | h
    · exact h
    · exact .inl h
    · rcases h with h | h
      · exact .inr (.inr (by
          unfold at' at h
          rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
            X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
          rw [X86.Sym.inRange_iff hOn]; omega))
      · exact .inr (.inr (by
          unfold at' at h
          rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
            X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
          rw [X86.Sym.inRange_iff hOn]; omega))
  -- the result's words the walk does not write
  have ow : ∀ o, o + 8 ≤ 24 ∨ 32 ≤ o ∧ o + 8 ≤ 232 → word d0 (at' (outP m) o) = word st.data.dmem (at' (outP m) o) :=
    fun o ho' => hf1.word fun i hi h => by
      have e : (at' (outP m) o + BitVec.ofNat 64 i).toNat = (outP m).toNat + (o + i) := by
        unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
      rcases h with h | h | h
      · have hW := (win_facts hs).1
        have hA := ho.w
        unfold WinM at h
        unfold NoWrap nWn at hW
        unfold Apart nWn at hA
        rw [X86.Sym.inRange_iff (by omega), e] at h
        omega
      · unfold at' at h
        rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
          X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
        unfold at' at e
        rw [e] at h
        omega
      · unfold at' at h
        rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
          X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
        unfold at' at e
        rw [e] at h
        omega
  -- the trace's words: copied
  have tw : ∀ o, o + 8 ≤ 168 → word d0 (at' (outP m) (56 + o)) = word st0.data.dmem (at' (Fr m) (736 + o)) :=
    fun o ho' => by
      rw [ow _ (.inr ⟨by omega, by omega⟩), ← at_add]
      refine (X86.Pilot.Coord.word_move (fun j hj => hX.tr j hj) (o := o) (by omega)).trans ?_
      rw [← fw0 hs ho hS0 (o := 736 + o) (by omega) (by omega)]
      exact congrArg _ (at_add _ _ _)
  have e224 : word d0 (at' (outP m) 224) = BitVec.ofNat 64 (countsOf S (ctx m) s) := by
    rw [ow 224 (.inr ⟨by decide, by decide⟩), show at' (outP m) 224 = at' (at' (outP m) 56) 168 from
      (at_add (outP m) 56 168).symm]
    refine (X86.Pilot.Coord.word_move (fun j hj => hX.tr j hj) (o := 168) (by decide)).trans ?_
    rw [show at' (Fr m) 736 + BitVec.ofNat 64 168 = at' (Fr m) 904 from at_add (Fr m) 736 168]
    exact hX.w904
  have hMv : HdrMv st0.data.dmem d0 (at' (Fr m) 272) (outP m) 24 := fun i hi => by
    rw [at_add]
    rw [show at' (outP m) (8 * i) = at' (outP m) (8 * i) from rfl, ow _ (.inl (by omega))]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [show at' (outP m) (8 * 0) = at' (outP m) 0 from rfl]; exact (hX.hdr 0 (by decide)).1
    · exact (hX.hdr 1 (by decide)).1
    · exact (hX.hdr 2 (by decide)).1
  have hUv : HdrMv st0.data.dmem d0 (at' (Fr m) 376) (at' (outP m) 32) 24 := fun i hi => by
    rw [at_add, at_add, ow _ (.inr ⟨by omega, by omega⟩)]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact (hX.hdr 0 (by decide)).2
    · exact (hX.hdr 1 (by decide)).2
    · exact (hX.hdr 2 (by decide)).2
  have hTv : HdrMv st0.data.dmem d0 (at' (Fr m) 736) (at' (outP m) 56) 168 := fun i hi => by
    rw [at_add, at_add]
    exact tw _ hi
  have hRv : ∀ t < 6, HdrMv st0.data.dmem d0 (at' (Fr m) (736 + 24 * t)) (at' (outP m) (56 + 24 * t)) 24 :=
    fun t ht => by
      have := hTv.sub (j := 3 * t) (k := 24) (by omega)
      rwa [at_add, at_add, show 8 * (3 * t) = 24 * t by omega] at this
  have hBv : HdrMv st0.data.dmem d0 (at' (Fr m) 880) (at' (outP m) 200) 24 := by
    have := hTv.sub (j := 18) (k := 24) (by decide)
    rwa [at_add, at_add] at this
  -- blocks: kept, fresh, apart from the result
  have hl := live0 hs ho hD
  have ag : ∀ b ∈ blocksT GR st0.data.dmem (Fr m) tp (ctx m).nops, Agree st0.data.dmem d0 b.1 b.2 :=
    fun b hb => blk_ag hs ho hD hr hb
  have apO : ∀ b ∈ blocksT GR st0.data.dmem (Fr m) tp (ctx m).nops, b.2 ≠ 0 → ∀ x k, x + k ≤ 248 → k ≠ 0 →
      Apart b.1 b.2 (at' (outP m) x) k := fun b hb hb0 x k hx hk =>
    apart_out ho (hr.fresh b hb) (hr.own b hb hb0).2 hb0 hx hk
  have hM : vblk st0.data.dmem (at' (Fr m) 272) 24 ∈ blocksT GR st0.data.dmem (Fr m) tp (ctx m).nops :=
    mem_MT GR _ _ _ _ (by simp)
  have hpg := hr.pages
  have capM : capAt st0.data.dmem (at' (Fr m) 272) ≠ 0 → (vblk st0.data.dmem (at' (Fr m) 272) 24).2 =
      capAt st0.data.dmem (at' (Fr m) 272) * 24 := fun h0 => by
    show blkAt _ _ _ = _; unfold blkAt; simp only [h0, ↓reduceIte]
  obtain ⟨pg, hlen, hpp⟩ := pagesAt_move hpg hMv (vblk_agree (ag _ hM)) (fun _ => hl _)
    (fun j hj => ⟨ag _ (mem_pageT GR _ _ _ _ hj), hl _⟩)
    (fun h0 => by
      have := apO _ hM (by rw [capM h0]; exact Nat.mul_ne_zero h0 (by decide)) 0 144 (by decide) (by decide)
      rw [at0] at this; rwa [capM h0] at this)
    fun j hj => by
      have := apO _ (mem_pageT GR _ _ _ _ hj) (Nat.succ_ne_zero _) 0 144 (by decide) (by decide)
      rwa [at0] at this
  have vk : ∀ {v : BitVec 64} {e x : Nat}, 0 < e → x + 24 ≤ 248 → VecAt st0.data.dmem v e →
      vblk st0.data.dmem v e ∈ blocksT GR st0.data.dmem (Fr m) tp (ctx m).nops →
      HdrMv st0.data.dmem d0 v (at' (outP m) x) 24 → VecAt d0 (at' (outP m) x) e :=
    fun {v} {e} {x} he hx hv hm hw =>
    vecAt_move hv hw (fun _ => vblk_agree (ag _ hm)) (fun _ => hl _) fun h0 => by
      have hb0 : (vblk st0.data.dmem v e).2 = capAt st0.data.dmem v * e := by
        show blkAt _ _ _ = _; unfold blkAt; simp only [h0, ↓reduceIte]
      have := apO _ hm (by rw [hb0]; exact Nat.mul_ne_zero h0 (by omega)) x 24 hx (by decide)
      rwa [hb0] at this
  have hU : vblk st0.data.dmem (at' (Fr m) 376) 4 ∈ blocksT GR st0.data.dmem (Fr m) tp (ctx m).nops :=
    mem_MT GR _ _ _ _ (by simp [at_add])
  have hBc : vblk st0.data.dmem (at' (Fr m) 880) 4 ∈ blocksT GR st0.data.dmem (Fr m) tp (ctx m).nops :=
    mem_OT GR _ _ _ _ (by simp)
  have hcells := cell_move hlen hpp fun j hj => ag _ (mem_pageT GR _ _ _ _ hj)
  have hused : s.mem.used < 2 ^ 62 := by
    have h1 := hr.used
    have h2 := hr.pages.len
    unfold UsedOk at h1
    have e : usedAt st0.data.dmem (at' (Fr m) 272) = s.mem.used := congrArg MemW.used dec.1
    omega
  have hc32 : s.mem.counts < 2 ^ 32 := by
    have e : s.mem.counts = u32 st0.data.dmem (at' (Fr m) 408) := by
      have h := congrArg MemW.counts dec.1
      simp only [memOf, at_add] at h
      exact h.symm
    rw [e]
    exact wordN4_lt (((fr_map hs).1.of_kept bd.cf.kept).shift (o := 408) (n' := 4) (by decide))
  have hbc := maxBc_lt hX.mx.ok (ctx m).nops
  refine ⟨⟨?_, pg, fun c => by rw [hcells c]; exact congrArg (fun mw => mw.cell c) dec.1, ?_,
    vk (by decide) (by decide) hr.unread hU hUv,
    ?_, fun t ht => vk (by decide) (by omega) (hr.rows t ht) (mem_rowT GR _ _ _ _ ht) (hRv t ht),
    vk (by decide) (by decide) hr.bc hBc hBv, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e
    have h0 := hMv 0 (by decide)
    rw [Nat.mul_zero, at0, at0, e] at h0
    have hc := hpg.cap
    unfold capAt at hc
    rw [← h0] at hc
    exact absurd hc (by decide)
  · rw [hw24, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := npow2_le s.mem.used; omega)
  · rw [hUv.ptr (by decide), hUv.len (by decide), u32s_congr (agree_elems hr.unread (ag _ hU))]
    have hu : (memOf st0.data.dmem (at' (Fr m) 272)).unread = s.mem.unread := congrArg MemW.unread dec.1
    rw [← hu]
    show _ = u32s _ (ptrAt _ (at' (at' (Fr m) 272) 104)) (lenAt _ (at' (at' (Fr m) 272) 104))
    rw [at_add]
  · rw [trOf_move hTv (fun t ht => by rw [at_add]; exact agree_elems (hr.rows t ht) (ag _ (mem_rowT GR _ _ _ _ ht)))
      (by rw [at_add]; exact agree_elems hr.bc (ag _ hBc)), dec.2.2.2]
  · rw [e224, BitVec.toNat_ofNat]
    unfold countsOf
    exact Nat.mod_eq_of_lt (by omega)
  · rw [hw232, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hX.mx.ok.steps; unfold maxSteps at this; omega)
  · rw [hw240, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold outBlocks ob0 pgL rwL
    rw [hMv.vblk, hlen, List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)], hUv.vblk, at_add,
      List.map_congr_left fun t ht => (hRv t (List.mem_range.mp ht)).vblk 4, hBv.vblk]

end

end

end X86.Pilot.ExecScalarsRest
