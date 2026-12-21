module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Field.EWMem

namespace NativeRustcVmArm.Arrays

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field
open NativeRustcVm (ewsOf EWAt)

public section

variable {m0 st st' : MachineData} {F N on : Nat} {oa : BitVec 64}
  {slots : List (Nat × XReg)}

/-- The subregion used for a local extension word lies above a callee's stack. -/
theorem Body.localEW (hb : Body m0 F N slots oa on st) (g : Geo m0 F N)
    {o : Nat} (ho : o + 24 ≤ F) {C : Nat} (hC : F + C ≤ N) :
    Readable st (st.regs.SP.toBitVec + BitVec.ofNat 64 o) 24 ∧
      OffStack st (st.regs.SP.toBitVec + BitVec.ofNat 64 o) 24 C := by
  have hwf := g.frame_wf hb.kept
  have hfnw : NoWrap (stackBelow m0 F) F := hwf.noWrap 0 _ _ rfl
  have hbase := g.base_toNat
  have hlt := m0.regs.SP.toNat_lt
  have hle := g.le
  have hN := g.sp_toNat
  have hsp : st.regs.SP.toNat = m0.regs.SP.toNat - F :=
    (congrArg BitVec.toNat hb.sp).trans g.base_toNat
  have hs : C ≤ st.regs.SP.toNat := by rw [hsp]; have := g.sp_toNat; omega
  rw [show (st.regs.SP.toBitVec + BitVec.ofNat 64 o) = stackBelow m0 F + BitVec.ofNat 64 o from
    congrArg (· + BitVec.ofNat 64 o) hb.sp]
  refine ⟨⟨?_, NativeRustcVm.NoWrap.sub hfnw ho⟩, Or.inr ?_⟩
  · intro j hj
    rw [NativeRustcVm.addr_add]
    exact hwf.mapped 0 _ _ rfl _ (by omega)
  · rw [stackBelow_toNat' hs, toNat_add_ofNat' (by omega), g.base_toNat, hsp]
    omega

set_option linter.concreteInstances false

/-- An external argument apart from the entire stack is apart from a callee's stack. -/
theorem Body.offCallee (hb : Body m0 F N slots oa on st) (g : Geo m0 F N)
    {a : BitVec 64} {n C : Nat} (hC : F + C ≤ N) (ha : OffStack m0 a n N) :
    OffStack st a n C := by
  have hs : st.regs.SP.toNat = m0.regs.SP.toNat - F := by
    change st.regs.SP.toBitVec.toNat = _
    exact (congrArg BitVec.toNat hb.sp).trans g.base_toNat
  have hN := g.sp_toNat
  unfold OffStack Apart at ha ⊢
  rw [g.below_toNat] at ha
  rw [stackBelow_toNat' (by omega), hs]
  omega

/-- A write to a local slot, and optionally to the stack below the frame, preserves the body.
The local slot must finish before the first saved register. -/
theorem Body.local_write (hb : Body m0 F N slots oa on st) (g : Geo m0 F N)
    {o n C : Nat} (hon : o + n ≤ F) (hC : F + C ≤ N)
    (hslots : ∀ p ∈ slots, o + n ≤ p.1 ∧ p.1 + 8 ≤ F)
    (hkeep : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) →
      st'.regs.getXReg r = st.regs.getXReg r)
    (hsp : st'.regs.SP = st.regs.SP) (hk : Kept st.dmem st'.dmem)
    (hso : SameOutside st.dmem st'.dmem (fun p ↦
      InRange (st.regs.SP.toBitVec + BitVec.ofNat 64 o) n p ∨ InRange (stackBelow st C) C p)) :
    Body m0 F N slots oa on st' := by
  have hwf := g.frame_wf hb.kept
  have hfnw : NoWrap (stackBelow m0 F) F := hwf.noWrap 0 _ _ rfl
  have hspN := g.sp_toNat
  have hlt := m0.regs.SP.toNat_lt
  have hle := g.le
  have hbase := g.base_toNat
  have hbn : (stackBelow m0 F + BitVec.ofNat 64 o).toNat = (stackBelow m0 F).toNat + o :=
    toNat_add_ofNat' (by omega)
  have hsub : NoWrap (stackBelow m0 F + BitVec.ofNat 64 o) n := NativeRustcVm.NoWrap.sub hfnw hon
  have hframe (p : BitVec 64) (hp : InRange (st.regs.SP.toBitVec + BitVec.ofNat 64 o) n p) :
      InRange (stackBelow m0 N) N p := by
    rw [hb.sp] at hp
    change InRange (stackBelow m0 F + BitVec.ofNat 64 o) n p at hp
    rw [inRange_iff, NativeRustcVm.inRange_iff hsub, hbn, hbase] at hp
    rw [inRange_iff, NativeRustcVm.inRange_iff (stack_noWrap g.ok), g.below_toNat]
    omega
  refine ⟨by rw [hsp]; exact hb.sp, ?_, fun r hr hn ↦ (hkeep r hr hn).trans (hb.regs r hr hn),
    ?_, fun p h ↦ hk p (hb.kept p h)⟩
  · intro p hp j hj
    rw [List.length_map, List.length_range] at hj
    rw [NativeRustcVm.addr_add, hso _ ?_, ← NativeRustcVm.addr_add]
    · exact hb.frame p hp j (by simpa using hj)
    · rintro (ha | ha)
      · rw [hb.sp] at ha
        change InRange (stackBelow m0 F + BitVec.ofNat 64 o) n
          (stackBelow m0 F + BitVec.ofNat 64 (p.1 + j)) at ha
        rw [inRange_iff, NativeRustcVm.inRange_iff hsub, hbn,
          toNat_add_ofNat' (by have := hslots p hp; omega)] at ha
        have := (hslots p hp).1
        omega
      · unfold stackBelow at ha
        rw [hb.sp] at ha
        exact not_inRange_below (by have := hslots p hp; have := m0.regs.SP.toNat_lt; omega) ha
  · intro p hp
    rw [hso p ?_]
    · exact hb.same p hp
    · rintro (ha | ha)
      · exact hp (Or.inr (hframe p ha))
      · unfold stackBelow at ha
        rw [hb.sp] at ha
        exact hp (Or.inr (inRange_stack hC hspN ha))

/-- Specializing the frame rule to an `EW::mul` writing its indirect result in the frame. -/
theorem Body.mulLocal (hb : Body m0 F N slots oa on st) (g : Geo m0 F N)
    {o : Nat} (ho : o + 24 ≤ F) (hC : F + ewMulStack ≤ N)
    (hslots : ∀ p ∈ slots, o + 24 ≤ p.1 ∧ p.1 + 8 ≤ F)
    (hout : st.regs.X0.toBitVec = st.regs.SP.toBitVec + BitVec.ofNat 64 o)
    (hpost : EWMulPost st st') : Body m0 F N slots oa on st' := by
  obtain ⟨_, hs, hk⟩ := hpost
  rw [hout] at hs
  exact hb.local_write g ho hC hslots (fun r hr _ ↦ hk.1 r hr) hk.2.1 hk.2.2 hs

/-- Local frame bytes are part of the caller's full stack budget. -/
theorem Body.localRange (hb : Body m0 F N slots oa on st) (g : Geo m0 F N)
    {o n : Nat} (h : o + n ≤ F) {p : BitVec 64}
    (hp : InRange (st.regs.SP.toBitVec + BitVec.ofNat 64 o) n p) :
    InRange (stackBelow m0 N) N p := by
  rw [hb.sp] at hp
  have hf : InRange (stackBelow m0 F) F p := Arrays.inRange_mono hp h
  exact inRange_stack (sp := m0.regs.SP.toBitVec) (F := 0) (n := F) (S := N)
    (by simpa using g.le) g.sp_toNat (by simpa only [BitVec.sub_zero, stackBelow] using hf)

/-- A symbolic block updating only the indicated local range of its frame. -/
theorem Body.of_scratch [Kraken.Labels] (hb : Body m0 F N slots oa on st) (g : Geo m0 F N)
    {o n : Nat} {S : SState} (hm : Match (frameEnv m0 st F) S st')
    (hsp : S.sp = .ptr 0 0)
    (hkeep : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → S.reg r = some (.reg r))
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    (hon : o + n ≤ F) (hslots : ∀ p ∈ slots, o + n ≤ p.1 ∧ p.1 + 8 ≤ F) :
    Body m0 F N slots oa on st' ∧
      SameOutside st.dmem st'.dmem (InRange (st.regs.SP.toBitVec + BitVec.ofNat 64 o) n) := by
  have wf := g.frame_wf hb.kept
  have hn : NoWrap (stackBelow m0 F) F := wf.noWrap 0 _ _ rfl
  have hbase := g.base_toNat
  have hlt := m0.regs.SP.toNat_lt
  have hle := Nat.le_trans g.le g.sp_toNat
  have hoff : (stackBelow m0 F + BitVec.ofNat 64 o).toNat = (stackBelow m0 F).toNat + o :=
    toNat_add_ofNat' (by omega)
  have hs : SameOutside st.dmem st'.dmem (InRange (st.regs.SP.toBitVec + BitVec.ofNat 64 o) n) := by
    intro p hp
    refine hm.get?_mem0 wf fun ⟨w, hw', b, sz, hr, h0, h1⟩ ↦ hp ?_
    obtain ⟨hw0, hlo, hhi⟩ := hw w hw'
    rw [hw0] at hr
    cases hr
    rw [hb.sp, inRange_iff]
    change NativeRustcVm.InRange (stackBelow m0 F + BitVec.ofNat 64 o) n p
    rw [NativeRustcVm.inRange_iff (NativeRustcVm.NoWrap.sub hn hon), hoff]
    change (stackBelow m0 F).toNat + w.off ≤ p.toNat at h0
    change p.toNat < (stackBelow m0 F).toNat + w.off + w.n at h1
    omega
  refine ⟨hb.local_write g hon (Nat.add_zero F ▸ g.le) hslots
    (fun r hr hnot ↦ UInt64.toBitVec_inj.mp (hm.regs r _ (hkeep r hr hnot))) ?_ (hm.kept wf)
    (fun p hp ↦ hs p (fun h ↦ hp (Or.inl h))), hs⟩
  apply UInt64.toBitVec_inj.mp
  rw [hm.sp, hsp, hb.sp]
  simp [Sym.eval]

/-- A readable slice element has its entry value until an output overlapping it is written. -/
theorem Body.inputEW (hb : Body m0 F N slots 0 0 st) (g : Geo m0 F N)
    {a n : UInt64} (h : SliceOk m0 a n N) {i : Nat} (hi : i < n.toNat) :
    let p := a.toBitVec + BitVec.ofNat 64 (24 * i)
    let v := (ewsOf m0.dmem a.toBitVec n.toNat)[i]'(by simpa using hi)
    Readable st p 24 ∧ OffStack m0 p 24 N ∧ EWAt st.dmem p v := by
  obtain ⟨hr, ha⟩ := h
  have hp := elem_mapped hr hb.kept hi
  have hoff : OffStack m0 (a.toBitVec + BitVec.ofNat 64 (24 * i)) 24 N := by
    unfold OffStack Apart at ha ⊢
    rw [toNat_add_ofNat' (by have := hr.2; change a.toBitVec.toNat + 24 * n.toNat ≤ _ at this; omega)]
    omega
  refine ⟨hp, hoff, ?_⟩
  rw [← elem_of_apart hb.same g.ok hr.2 ha (apart_zero _ _) noWrap_zero hi]
  exact ewAt_readable hp

/-- Snapshot the frame for the sret epilogue, which need not preserve its local temporaries. -/
theorem Body.for_return (hb : Body m0 F N slots 0 0 st) (hle : ∀ p ∈ slots, p.1 + 8 ≤ F) :
    Fr m0 st F N (slots.map (·.2)) st ∧ Slots m0 st F (slots.map Prod.swap) := by
  refine ⟨⟨hb.sp, hb.regs, fun _ _ ↦ rfl, ?_, hb.kept⟩, ?_⟩
  · intro p hp
    exact hb.same p (by simpa [InRange] using hp)
  · rintro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨hle q hq, hb.frame q hq⟩

/-- Read the three words of an extension value from symbolic region `r`. -/
theorem loadEW {env : Env} {r o : Nat} {v : NativeVm.Model.EW}
    (h : EWAt env.mem0 (env.base r + BitVec.ofNat 64 o) v) :
    env.load r o 8 = v.c0.toBitVec ∧ env.load r (o + 8) 8 = v.c1.toBitVec ∧
      env.load r (o + 16) 8 = v.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  exact ⟨load_word h0, load_word (by rwa [← NativeRustcVm.addr_add]),
    load_word (by rwa [← NativeRustcVm.addr_add])⟩

/-- Three symbolic stores initialize an indirect extension word. -/
theorem writeEW [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} {r o n : Nat}
    {a : BitVec 64} {v0 v1 v2 : Sym} (hm : Match env S m) (hr : env.regions[r]? = some (a, n))
    (hn : o + 24 ≤ n) (h0 : ∀ j < 8, findWrite r (o + j) S.mem = some (v0, j))
    (h1 : ∀ j < 8, findWrite r (o + 8 + j) S.mem = some (v1, j))
    (h2 : ∀ j < 8, findWrite r (o + 16 + j) S.mem = some (v2, j)) :
    EWAt m.dmem (a + BitVec.ofNat 64 o)
      ⟨UInt64.ofBitVec (v0.eval env), UInt64.ofBitVec (v1.eval env), UInt64.ofBitVec (v2.eval env)⟩ := by
  apply NativeRustcVm.ewAt_iff.mpr
  exact ⟨wordAt_write hm hr (by omega) h0,
    by rw [NativeRustcVm.addr_add]; exact wordAt_write hm hr (by omega) h1,
    by rw [NativeRustcVm.addr_add]; exact wordAt_write hm hr (by omega) h2⟩

end
end NativeRustcVmArm.Arrays
