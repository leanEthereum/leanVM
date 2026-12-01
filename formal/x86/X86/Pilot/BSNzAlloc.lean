module

public import X86.Pilot.BSNzFree

/-!
# `deferred::bytecode_sums`: a call to `__rust_alloc(n, 8)`

`ralloc_step`: from a walk's call leaf with RSP at the frame's 8, `__rust_alloc(n, 8)` by its contract (libc's
allocator succeeding): the continuation gets the frame, the callee-saved registers, the block (`NBlk`), the bytes
outside it, the registry and the window below the frame's 8 as they were, the registry's entries, `Kept`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- **`__rust_alloc(n, 8)`** from the frame's 8. -/
theorem ralloc_step {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {D : Nat}
    {m : MachineData} (hpre : Pre D m) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hcf : CallFrame m (B m) (ws m) st.data) (hpc : Stop.Ok env k st (.call raL i))
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 8) {n : Nat} (hdi : (reg st.data .rdi).toNat = n)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 8) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      CallFrame m (B m) (ws m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      NBlk m (reg st'.data .rax) n st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem
        (fun q => InRange (reg st'.data .rax) n q ∨ InRange base size q ∨
          InRange (RustAlloc.W st.data) (stack + 32) q) →
      (∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) →
      Kept st.data.dmem st'.data.dmem → Fresh st.data.dmem st'.data.dmem (reg st'.data .rax) n →
      (RustAlloc.W st.data).toNat = (rspOf m).toNat - 224 - (stack + 32) →
      Eventually stepX R st') : Eventually stepX R st := by
  have hk := hcf.kept
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hs : (rspOf st.data).toNat = (rspOf m).toNat - 224 := by rw [hsp, fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hwn : (RustAlloc.W st.data).toNat = (rspOf m).toNat - 224 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by omega_only [hs, h0, hk0]), hs]
  have hP : RustAlloc.Pre st.data := by
    refine ⟨by unfold RustAlloc.alignOf; rw [hsi]; decide, by omega_only [hs, h0, hk0], ?_, ?_, ?_,
      hcf.df.trans hpre.df⟩
    · exact (part_ok hpre.wMap hpre.wNw hk (by omega_only [hwn, hW, h0, hk0]) (by omega_only [hwn, hW, h0, hk0])).1
    · unfold NoWrap; omega_only [hwn, h0, h1, hk0]
    · unfold Apart; have := hpre.wG; unfold Apart at this; omega_only [this, hwn, hW, h0, hk0]
  refine CallFrame.step (X := fun q => st.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (RustAlloc.W st.data) (stack + 32) q) hcf hpc hra hP ?_ ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · intro d' hq
    obtain ⟨⟨-, hok, hsv⟩, h0'⟩ := hq
    obtain ⟨hF, -, -, hfr⟩ := hok h0'
    refine ⟨hfr.mono fun q hq => ?_, hsv⟩
    rcases hq with hq | hq | hq
    · exact .inl (fresh_in hF hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
  · intro p hp' j hj hx
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
    obtain ⟨hl1, hl2⟩ : 184 ≤ p.1 ∧ p.1 ≤ 232 := by
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact word_miss2 hpre hk (by omega_only [hl2, hj]) (n := stack + 32) (lo := RustAlloc.W st.data)
      (by rw [hwn, hB]; omega_only [h0, hk0, hl1]) hx
  obtain ⟨⟨-, hok, hsv⟩, h0'⟩ := hq
  obtain ⟨hF, -, hA, hfr⟩ := hok h0'
  unfold RustAlloc.sizeOf at hF hA hfr
  rw [hdi] at hF hA hfr
  exact cont st2 hpc2 (rsp_back hsp hsp2) hcf2 hcs2 (NBlk.of_fresh hk hF h0' hA.1) hfr
    (fun q hq => live_adds hF hn hA hq) hsv.2.1 hF hwn

/-- A frame word from the frame's 8 on, through `__rust_alloc`. -/
theorem alloc_fword {D : Nat} {m d1 : MachineData} (hpre : Pre D m) {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (hb : NBlk m p n d')
    (hf : SameOutside d d' (fun q => InRange p n q ∨ InRange base size q ∨ InRange (RustAlloc.W d1) (stack + 32) q))
    (hwn : (RustAlloc.W d1).toNat = (rspOf m).toNat - 224 - (stack + 32)) {o : Nat} (ho1 : 8 ≤ o)
    (ho2 : o + 8 ≤ 240) : word d' (B m + BitVec.ofNat 64 o) = word d (B m + BitVec.ofNat 64 o) := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  refine hf.word fun j hj hx => ?_
  rcases hx with hx | hx | hx
  · have e1 := fresh_in hb.fresh hx
    have e2 := hBm (o + j) (by omega_only [ho2, hj])
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e1
    rw [e1] at e2
    exact absurd e2 (by decide)
  · exact word_miss2 hpre (Kept.refl m.dmem) (d := m) (by omega_only [ho2, hj]) (n := 0) (lo := B m)
      (by omega_only []) (.inr (.inl hx))
  · exact word_miss2 hpre (Kept.refl m.dmem) (d := m) (by omega_only [ho2, hj]) (n := stack + 32)
      (lo := RustAlloc.W d1) (by rw [hwn, hB]; omega_only [h0, hk0, ho1]) (.inr (.inr hx))

end

end X86.Pilot.BS
