module

public import X86.Pilot.ProjFreeKit
public meta import X86.Code.F.Project_97fe86b2
public meta import X86.Sym

/-!
# `Terms::project`: after a part's `free`

`A149`: part `b` handled, the frees' state before `b + 1`. `w149`: the next part's head, or after the last part the
last free (`step149`). Also the frees' state carried over a part without a buffer (`fs_skip`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project_97fe86b2 X86.Pilot.ProjWalks

@[expose] public section

theorem add24 (x : BitVec 64) (y : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (x + BitVec.ofNat 64 y) = x + BitVec.ofNat 64 (y + 24) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [AllocModel] [XHostV]

/-- **After part `b`'s `free`** (149). -/
structure A149 (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 149)
  fs : FS D X m p c q d0 (b + 1) st.data
  lt : b < tot m
  rbx : st.data.regs.get64 .rbx = p + BitVec.ofNat 64 (24 * b + 8)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m - b)
  r15 : st.data.regs.get64 .r15 = p

omit [XHostV] in
/-- The frees' state over a walk writing nothing. -/
theorem fs_mem {D : Nat} {X : PIx} {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {b : Nat}
    {d d' : MachineData} (hfs : FS D X m p c q d0 b d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hsp : rspOf d' = B m + BitVec.ofNat 64 8) : FS D X m p c q d0 b d' :=
  ⟨hsp, ⟨by rw [hd]; exact hfs.cf.words, hdf.trans hfs.cf.df, by rw [hd]; exact hfs.cf.kept⟩,
    by rw [hd]; exact hfs.same, fun a ha hn => by rw [hd]; exact hfs.kept a ha hn,
    fun a ha => by rw [hd]; exact hfs.lv a ha, by rw [hd]; exact hfs.rows, by rw [hd]; exact hfs.w0,
    by rw [hd]; exact hfs.w8, by rw [hd]; exact hfs.w16⟩

omit [XHostV] in
/-- A part without a buffer: nothing more freed. -/
theorem fs_skip {D : Nat} {X : PIx} {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {b : Nat}
    {d d' : MachineData} (hfs : FS D X m p c q d0 b d) (hc : pcap d0 p b = 0) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (hsp : rspOf d' = B m + BitVec.ofNat 64 8) : FS D X m p c q d0 (b + 1) d' := by
  have h0 := fs_mem hfs hd hdf hsp
  have hsame : SameOutside d0 d'.dmem (fun a => InRange q (16 * (nSeq m * row m)) a ∨ InRange (resP m) 24 a ∨
      InRange (K D X m) (Z D X) a ∨ InRange base size a ∨ Freed d0 p (b + 1) a) := h0.same.mono fun a ha => by
    rcases ha with ha | ha | ha | ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ((freed_succ0 hc).mpr ha))))
  have hkept : ∀ a, (d0.get? a).isSome → ¬Freed d0 p (b + 1) a → (d'.dmem.get? a).isSome := fun a ha hn =>
    h0.kept a ha fun h' => hn ((freed_succ0 hc).mpr h')
  exact ⟨hsp, h0.cf, hsame, hkept, fun a ha => h0.lv a fun b' hb' => ha b' (by omega), h0.rows, h0.w0, h0.w8,
    h0.w16⟩

/-- The next part's head or the last free, from the frees' state before `b + 1`. -/
theorem to_next {D k : Nat} {X : PIx} {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {b : Nat}
    {st1 : MachineState} (hfs : FS D X m p c q d0 (b + 1) st1.data)
    (hbx : st1.data.regs.get64 .rbx = p + BitVec.ofNat 64 (24 * (b + 1) + 8))
    (h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m - (b + 1))) (h15 : st1.data.regs.get64 .r15 = p)
    (hpc : st1.pc = Host.addrOf (k + 144) ∧ b + 1 < tot m ∨ st1.pc = Host.addrOf (k + 160) ∧ b + 1 = tot m) :
    F144 D k X m p c q d0 (b + 1) st1 ∨ C160 D k X m p c q d0 st1 := by
  rcases hpc with ⟨hpc, hlt⟩ | ⟨hpc, he⟩
  · exact .inl ⟨hpc, hfs, hlt, hbx, h14, h15⟩
  · rw [he] at hfs
    exact .inr ⟨hpc, hfs, h15⟩

end

end

end X86.Pilot.Proj
