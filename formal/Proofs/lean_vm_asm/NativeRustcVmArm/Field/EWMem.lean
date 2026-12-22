module

public import NativeRustcVmArm.Field.Prologue
public import NativeRustcVmArm.Basic
public import NativeRustcVm.Arrays.ReadLemmas

/-! # Framed loads and stores for indirect field values -/

namespace NativeRustcVmArm.Field

open NativeRustcArm NativeRustcArm.Sym
open NativeRustcVm (EWAt WordAt wordBytes)

public section

private theorem wordBytes_eq_map (w : UInt64) :
    wordBytes w = (List.range 8).map (byteOf w.toBitVec) := by
  rw [NativeRustcVm.wordBytes_eq]
  rfl

/-- Read a word of a symbolic region. -/
theorem load_word {env : Env} {r o : Nat} {w : UInt64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) w) : env.load r o 8 = w.toBitVec := by
  change BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (wordBytes w) at h
  rw [wordBytes_eq_map] at h
  rw [Env.load_of_bytesAt (by simp) h, ofInt_ofBytes_byteOf']

/-- Read back a word stored by the block. -/
theorem wordAt_write [Labels] {env : Env} {S : SState} {m : MachineData} {r o n : Nat}
    {a : BitVec 64} {v : Sym} (hm : Match env S m) (hr : env.regions[r]? = some (a, n))
    (hn : o + 8 ≤ n) (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (a + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env)) := by
  change BytesAt m.dmem _ (wordBytes _)
  rw [wordBytes_eq_map, UInt64.toBitVec_ofBitVec]
  exact hm.bytesAt_write hr hn hw

/-- A mapped region stays readable when a block or callee retains its allocated bytes. -/
theorem Readable.keep {m m' : MachineData} {a : BitVec 64} {n : Nat}
    (h : Readable m a n) (hk : Kept m.dmem m'.dmem) : Readable m' a n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2⟩

/-- A read-only region outside an allowed write set keeps its extension word. -/
theorem ewAt_keep {d d' : DataMem} {a : BitVec 64} {w : NativeVm.Model.EW}
    {R : BitVec 64 → Prop} (hw : EWAt d a w) (h : SameOutside d d' R)
    (hR : ∀ p, InRange a 24 p → ¬ R p) : EWAt d' a w := by
  refine NativeRustcVm.BytesAt.of_sameOutside hw h (fun i hi => hR _ ?_)
  rw [NativeRustcVm.length_ewBytes] at hi
  exact NativeRustcVm.inRange_add hi (by native_decide)

/-- Reading a mapped extension word gives its three limbs. -/
theorem ewAt_readable {m : MachineData} {a : BitVec 64} (h : Readable m a 24) :
    EWAt m.dmem a (NativeRustcVm.ewOf m.dmem a) := by
  have word (o : Nat) (ho : o + 8 ≤ 24) :
      WordAt m.dmem (a + BitVec.ofNat 64 o)
        (NativeRustcVm.wordOf m.dmem (a + BitVec.ofNat 64 o)) := by
    change NativeRustcVm.BytesAt m.dmem _ (wordBytes _)
    rw [NativeRustcVm.wordOf, NativeRustcVm.wordBytes_ofNat_leNat (by simp [NativeRustcVm.bytesFrom])]
    intro i hi
    simp only [NativeRustcVm.bytesFrom, List.length_map, List.length_range] at hi
    simp only [NativeRustcVm.bytesFrom, List.getElem_map, List.getElem_range]
    rw [NativeRustcVm.addr_add_add]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 (o + i) (by omega))
    rw [hb]
    rfl
  refine NativeRustcVm.ewAt_iff.mpr ⟨?_, word 8 (by native_decide), word 16 (by native_decide)⟩
  change WordAt m.dmem a (NativeRustcVm.wordOf m.dmem a)
  simpa only [BitVec.add_zero] using word 0 (by native_decide)

/-- A data region apart from the stack does not contain a stack byte. -/
theorem data_offStack {m : MachineData} {a p : BitVec 64} {n N : Nat}
    (h : StackOk m N) (hn : NoWrap a n) (ha : OffStack m a n N) (hp : InRange a n p) :
    ¬ InRange (stackBelow m N) N p := by
  rw [inRange_iff, NativeRustcVm.inRange_iff hn] at hp
  rw [inRange_iff, NativeRustcVm.inRange_iff (noWrap_stackBelow h)]
  change a.toNat + n ≤ (stackBelow m N).toNat ∨ (stackBelow m N).toNat + N ≤ a.toNat at ha
  omega

/-- Adding a data region to a frame does not change its base, and the two regions are apart. -/
theorem frameApart {m : MachineData} {a : BitVec 64} {n F N : Nat}
    (g : Geo m F N) (ha : OffStack m a n N) : Apart (stackBelow m F) F a n := by
  change (stackBelow m F).toNat + F ≤ a.toNat ∨ a.toNat + n ≤ (stackBelow m F).toNat
  change a.toNat + n ≤ (stackBelow m N).toNat ∨ (stackBelow m N).toNat + N ≤ a.toNat at ha
  rw [g.base_toNat, g.below_toNat] at *
  have := g.sp_toNat
  have := g.le
  omega

/-- The frame and one disjoint region of data at the current block. -/
abbrev dataEnv (m0 m : MachineData) (F : Nat) (a : BitVec 64) (n : Nat) : Env :=
  Env.ofMachine m [(stackBelow m0 F, F), (a, n)]

theorem dataEnv_wf {m0 m : MachineData} {a : BitVec 64} {n F N : Nat}
    (g : Geo m0 F N) (hk : Kept m0.dmem m.dmem) (hr : Readable m a n)
    (ha : Apart (stackBelow m0 F) F a n) : (dataEnv m0 m F a n).WF := by
  have h := g.frame_wf hk
  refine Env.wf_of ⟨⟨h.mapped 0 _ _ rfl, h.noWrap 0 _ _ rfl⟩, hr, trivial⟩ ?_
  change [(stackBelow m0 F, F), (a, n)].Pairwise _
  exact .cons (by simpa using ha) (.cons (by simp) .nil)

/-- Run a block with its stack frame and one pointer register. -/
theorem match_data [Labels] {m0 m : MachineData} {a : BitVec 64} {n F N : Nat} {o : Int}
    {r : XReg} (g : Geo m0 F N)
    (hsp : m.regs.SP.toBitVec = stackBelow m0 F + BitVec.ofInt 64 o)
    (hr : (m.regs.getXReg r).toBitVec = a) :
    Match (dataEnv m0 m F a n) (init [(F, true), (n, false)] (.ptr 0 o) [(r, .ptr 1 0)]) m := by
  refine match_ofMachine ⟨rfl, ?_, rfl, nofun, trivial⟩ hsp ⟨?_, trivial⟩ trivial trivial trivial
  · intro _
    rw [g.base_toNat]
    have := g.ok.1
    have := g.f16
    have := g.sp_toNat
    have := g.le
    omega
  · change (m.regs.getXReg r).toBitVec = a + 0#64
    rw [BitVec.add_zero]
    exact hr

/-- Confinement to the initial stack of a write to its frame. -/
theorem written_stack {m0 : MachineData} {F N : Nat} (g : Geo m0 F N)
    {p : BitVec 64} {w : Write} (hle : w.off + w.n ≤ F)
    (hlo : (stackBelow m0 F).toNat + w.off ≤ p.toNat)
    (hhi : p.toNat < (stackBelow m0 F).toNat + w.off + w.n) :
    InRange (stackBelow m0 N) N p := by
  rw [inRange_iff, NativeRustcVm.inRange_iff (noWrap_stackBelow g.ok), g.below_toNat]
  rw [g.base_toNat] at hlo hhi
  have := g.le
  have := g.sp_toNat
  omega

/-- Convert a register equality from a block to words, without expanding the whole summary. -/
theorem reg_word [Labels] {env : Env} {S : SState} {m : MachineData} {r : XReg} {v : Sym}
    (hm : Match env S m) (hr : S.reg r = some v) :
    m.regs.getXReg r = UInt64.ofBitVec (v.eval env) :=
  UInt64.toBitVec_inj.mp ((hm.regs r v hr).trans (UInt64.toBitVec_ofBitVec _).symm)

section
variable [Host] {m0 m m1 : MachineData} {F N n : Nat} {a : BitVec 64}
  {used : List XReg} {slots : List (XReg × Nat)} {ds : List Directive} {k : Nat}
  {S : SState} {x : Exit}

/-- The first block may read one argument while installing the frame. -/
theorem prologue_data (g : Geo m0 F N) (hr : Readable m0 a n)
    (ha : Apart (stackBelow m0 F) F a n) {r : XReg}
    (hreg : (m0.regs.getXReg r).toBitVec = a)
    (hk : ds.IsInfixAt Host.prog k)
    (hrun : exec ds (init [(F, true), (n, false)] (.ptr 0 F) [(r, .ptr 1 0)]) = some (S, x))
    (hsp : S.sp = .ptr 0 0) (hkeep : keepsExcept used S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F)
    (hs : ∀ p ∈ slots, p.2 + 8 ≤ F ∧ ∀ i < 8, findWrite 0 (p.2 + i) S.mem = some (.reg p.1, i))
    {Q : MachineState → Prop}
    (cont : ∀ st, Match (dataEnv m0 m0 F a n) S st.data →
      PcOk (dataEnv m0 m0 F a n) x (Host.addrOf (k + ds.length)) st →
      Fr m0 st.data F N used st.data → Slots m0 st.data F slots →
      Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf k⟩ := by
  have hwf := dataEnv_wf g (fun _ h => h) hr ha
  have hm := match_data (n := n) (o := (F : Int)) g (by
    rw [BitVec.ofInt_natCast]
    exact (BitVec.sub_add_cancel _ _).symm) hreg
  refine exec_then hk hrun hwf hm fun st hm' hp => cont st hm' hp ?_ ?_
  · refine ⟨?_, fun r h₁ h₂ => ?_, fun _ _ => rfl, fun p hp => ?_, hm'.kept hwf⟩
    · rw [hm'.sp, hsp]; simp [Sym.eval, dataEnv]
    · exact UInt64.toBitVec_inj.mp (hm'.regs r _ (keepsExcept_reg hkeep h₁ h₂))
    · refine hm'.get?_mem0 hwf fun ⟨w, hmem, b, sz, hb, h₁, h₂⟩ => hp ?_
      obtain ⟨hidx, hbound⟩ := hw w hmem
      rw [hidx] at hb
      cases hb
      exact written_stack g hbound h₁ h₂
  · intro p hp
    obtain ⟨hbound, hwrite⟩ := hs p hp
    exact ⟨hbound, hm'.bytesAt_write (r := 0) (sz := F) rfl hbound hwrite⟩

/-- A read-only body block may load data without modifying the frame or the caller's memory. -/
theorem block_data (g : Geo m0 F N) (hF : Fr m0 m1 F N used m)
    (hr : Readable m a n) (ha : Apart (stackBelow m0 F) F a n) {r : XReg}
    (hreg : (m.regs.getXReg r).toBitVec = a)
    (hk : ds.IsInfixAt Host.prog k)
    (hrun : exec ds (init [(F, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 0)]) = some (S, x))
    (hsp : S.sp = .ptr 0 0) (hkeep : keepsExcept used S = true) (hmem : S.mem = [])
    {Q : MachineState → Prop}
    (cont : ∀ st, Match (dataEnv m0 m F a n) S st.data →
      PcOk (dataEnv m0 m F a n) x (Host.addrOf (k + ds.length)) st →
      Fr m0 m1 F N used st.data → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ := by
  have hwf := dataEnv_wf g hF.kept hr ha
  have hm := match_data (n := n) g (o := 0) (by simpa using hF.sp) hreg
  refine exec_then hk hrun hwf hm fun st hm' hp => cont st hm' hp ?_
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  refine ⟨?_, fun r h₁ h₂ => ?_, fun i hi => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hm'.sp, hsp]; simp [Sym.eval, dataEnv]
  · rw [← hF.regs r h₁ h₂]
    exact UInt64.toBitVec_inj.mp (hm'.regs r _ (keepsExcept_reg hkeep h₁ h₂))
  · rw [hd]; exact hF.frame i hi
  · rw [hd]; exact hF.same p hp
  · rw [hd]; exact hF.kept p hp

/-- A body block may write a scratch word below all the saved-register slots. -/
theorem scratch_data (g : Geo m0 F N) (hF : Fr m0 m1 F N used m)
    (hs : Slots m0 m1 F slots) (hr : Readable m a n)
    (ha : Apart (stackBelow m0 F) F a n) {r : XReg} {o size : Nat}
    (hreg : (m.regs.getXReg r).toBitVec = a)
    (hk : ds.IsInfixAt Host.prog k)
    (hrun : exec ds (init [(F, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 0)]) = some (S, x))
    (hsp : S.sp = .ptr 0 0) (hkeep : keepsExcept used S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + size)
    (hsize : o + size ≤ F) (hslots : ∀ p ∈ slots, o + size ≤ p.2)
    {Q : MachineState → Prop}
    (cont : ∀ st, Match (dataEnv m0 m F a n) S st.data →
      PcOk (dataEnv m0 m F a n) x (Host.addrOf (k + ds.length)) st →
      Fr m0 st.data F N used st.data → Slots m0 st.data F slots →
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m0 F + BitVec.ofNat 64 o) size) →
      Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ := by
  have hwf := dataEnv_wf g hF.kept hr ha
  have hm := match_data (n := n) g (o := 0) (by simpa using hF.sp) hreg
  have hfnw : (stackBelow m0 F).toNat + F ≤ 2 ^ 64 := hwf.noWrap 0 _ _ rfl
  refine exec_then hk hrun hwf hm fun st hm' hp => cont st hm' hp ?_ ?_ ?_
  · refine ⟨?_, fun r h₁ h₂ => ?_, fun _ _ => rfl, fun p hp => ?_, fun p hp => hm'.kept hwf _ (hF.kept _ hp)⟩
    · rw [hm'.sp, hsp]; simp [Sym.eval, dataEnv]
    · rw [← hF.regs r h₁ h₂]
      exact UInt64.toBitVec_inj.mp (hm'.regs r _ (keepsExcept_reg hkeep h₁ h₂))
    · refine (hm'.get?_mem0 hwf fun ⟨w, hmem, b, sz, hb, h₁, h₂⟩ => hp ?_).trans (hF.same p hp)
      obtain ⟨hidx, _, hend⟩ := hw w hmem
      rw [hidx] at hb
      cases hb
      exact written_stack g (hend.trans hsize) h₁ h₂
  · intro p hp
    obtain ⟨hbound, hbs⟩ := hs p hp
    refine ⟨hbound, fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add]
    refine (hm'.get?_mem0 hwf fun ⟨w, hmem, b, sz, hb, _, h₂⟩ => ?_).trans
      ((hF.frame _ (by omega)).trans (by rw [← addr_add]; exact hbs i (by simp [hi])))
    obtain ⟨hidx, _, hend⟩ := hw w hmem
    have := hslots p hp
    rw [hidx] at hb
    cases hb
    change (stackBelow m0 F).toNat + w.off + w.n >
      (stackBelow m0 F + BitVec.ofNat 64 (p.2 + i)).toNat at h₂
    rw [add_ofNat_toNat (by omega)] at h₂
    omega
  · intro p hp
    refine hm'.get?_mem0 hwf fun ⟨w, hmem, b, sz, hb, h₁, h₂⟩ => hp ?_
    obtain ⟨hidx, hlo, hhi⟩ := hw w hmem
    rw [hidx] at hb
    cases hb
    by_cases hz : size = 0
    · omega
    have haddr := add_ofNat_toNat (a := stackBelow m0 F) (i := o) (by omega)
    have hnw : NativeRustcVm.NoWrap (stackBelow m0 F + BitVec.ofNat 64 o) size :=
      NativeRustcVm.NoWrap.sub hfnw hsize
    exact (NativeRustcVm.inRange_iff hnw).mpr (by rw [haddr]; omega)

/-- The last block may store into the indirect result before releasing its frame. -/
theorem epilogue_data (g : Geo m0 F N) (hF : Fr m0 m1 F N used m)
    (hs : Slots m0 m1 F slots) (hr : Readable m a n)
    (ha : Apart (stackBelow m0 F) F a n) {r : XReg}
    (hreg : (m.regs.getXReg r).toBitVec = a)
    (hk : ds.IsInfixAt Host.prog k)
    (hrun : exec ds (init [(F, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 0)]) = some (S, .ret))
    (hsp : S.sp = .ptr 0 F) (hrest : restores slots used S = true)
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ n) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ Changes m0 st.data N a n ∧
      Saved m0 st.data ∧ Match (dataEnv m0 m F a n) S st.data) ⟨m, Host.addrOf k⟩ := by
  have hwf := dataEnv_wf g hF.kept hr ha
  have hm := match_data (n := n) g (o := 0) (by simpa using hF.sp) hreg
  have hload : ∀ p ∈ slots, (dataEnv m0 m F a n).load 0 p.2 8 = (m0.regs.getXReg p.1).toBitVec := by
    intro p hp
    obtain ⟨hbound, hbs⟩ := hs p hp
    apply load_word (w := m0.regs.getXReg p.1)
    change BytesAt m.dmem (stackBelow m0 F + BitVec.ofNat 64 p.2) (wordBytes _)
    rw [wordBytes_eq_map]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hF.frame _ (by omega), ← addr_add]
    exact hbs i (by simp [hi])
  simp only [restores, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hrest
  obtain ⟨⟨hs', h30⟩, hcs⟩ := hrest
  refine exec_then hk hrun hwf hm fun st hm' hp => .done _ ⟨?_, ?_, ⟨?_, ?_, ?_⟩, hm'⟩
  · obtain ⟨p, hp', hidx⟩ := h30
    have hret := UInt64.toBitVec_inj.mp ((hm'.regs p.1 _ (hs' p hp')).trans (hload p hp'))
    rw [XReg.idx_inj (r' := .X30) hidx] at hret
    change st.data.regs.X30 = m0.regs.X30 at hret
    simp only [PcOk, retOf] at hp ⊢
    rw [hp, hret]
  · intro p hp
    refine (hm'.get?_mem0 hwf fun ⟨w, hmem, b, sz, hb, h₁, h₂⟩ => hp (Or.inl ?_)).trans
      (hF.same p (fun hs => hp (Or.inr hs)))
    obtain ⟨hidx, hbound⟩ := hw w hmem
    rw [hidx] at hb
    cases hb
    exact (NativeRustcVm.inRange_iff hr.2).mpr ⟨by omega, by omega⟩
  · intro r hr
    have := hcs r (mem_allXRegs r)
    simp only [hr, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at this
    rcases this with ⟨p, hp, he⟩ | ⟨hu, hS⟩
    · rw [← XReg.idx_inj he]
      exact UInt64.toBitVec_inj.mp ((hm'.regs p.1 _ (hs' p hp)).trans (hload p hp))
    · rw [← hF.regs r hr fun hu' => hu r hu' rfl]
      exact UInt64.toBitVec_inj.mp (hm'.regs r _ hS)
  · apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp]
    change stackBelow m0 F + BitVec.ofInt 64 (F : Int) = m0.regs.SP.toBitVec
    rw [BitVec.ofInt_natCast]
    exact BitVec.sub_add_cancel _ _
  · exact fun p hp => hm'.kept hwf p (hF.kept p hp)

end

end

end NativeRustcVmArm.Field
