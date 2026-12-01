module

public import X86.Pilot.ExecScalarsLinkKit
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: slots of the `Mem`'s blocks

A walk's heap region inside a block of the `Mem` (a cell of a page, a chain's or an edge's slot): `slot` (data memory,
not wrapping, apart from the frame), `slot_out` (its bytes miss the header, the registry and another block).
`lk_idle`: `LK` through a walk that writes nothing. `vec_agree`: a vector's elements kept by a change that misses
its block.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead

@[expose] public section

variable [AllocModel] {S : Sem} {GR : GRep S}

/-- **A slot of a `Mem` block.** -/
theorem slot {m : MachineData} {st : MachineState} (bd : Body GR m st) {b : BitVec 64 × Nat}
    (hb : b ∈ memBlocks st.data.dmem (at' (Fr m) 272)) {o n : Nat} (hon : o + n ≤ b.2) (hn : 0 < n) :
    Mapped st.data.dmem (b.1 + BitVec.ofNat 64 o) n ∧ NoWrap (b.1 + BitVec.ofNat 64 o) n ∧
      Apart (F8 m) 1752 (b.1 + BitVec.ofNat 64 o) n ∧ (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o ∧
      NoWrap b.1 b.2 := by
  have hr := bd.rep
  have hbB : b ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := List.mem_append_left _ hb
  have h0 : b.2 ≠ 0 := by omega
  obtain ⟨hM, hN⟩ := hr.own b hbB h0
  have hW := hr.win b hbB h0
  have hs := bd.stk
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hN' := hN
  unfold NoWrap at hN'
  unfold Apart nWn at hW
  have e : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨hM.shift hon, by unfold NoWrap; omega, by unfold Apart; rw [e]; omega_only [hW, e2, e3, hsp, hc, hon], e,
    hN⟩

omit [AllocModel] in
/-- A byte of a slot is a byte of its block. -/
theorem in_blk {b : BitVec 64 × Nat} (hN : NoWrap b.1 b.2) {o n : Nat} (hon : o + n ≤ b.2) {q : BitVec 64}
    (hq : b.1.toNat + o ≤ q.toNat ∧ q.toNat < b.1.toNat + o + n) : InRange b.1 b.2 q := by
  unfold NoWrap at hN
  rw [X86.Sym.inRange_iff hN]
  omega

variable [XHostV]

/-- **`LK` through a walk that writes nothing.** -/
theorem lk_idle {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} {st st1 : MachineState}
    (kk : LK GR m s a1 a2 a3 mw g st) (hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q)
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = rspOf st.data)
    (hr : reg st1.data .r14 = reg st.data .r14) : LK GR m s a1 a2 a3 mw g st1 :=
  have bd := keep_scr kk.bd kk.dec (fun q _ => hall q) hk hdf hrsp
  kk.mv bd.1 bd.2 (fun _ _ _ _ => hall _) (fun _ _ => hall _) (fun _ _ => hall _) hr

omit [XHostV] in
/-- **A vector's elements kept** by a change that misses its block. -/
theorem vec_agree {d d1 : DataMem} {v : BitVec 64} {e : Nat} (hv : VecAt d v e) {C : BitVec 64 → Prop}
    (hf : SameOutside d d1 C) (hC : ∀ q, InRange (vblk d v e).1 (vblk d v e).2 q → ¬C q) :
    Agree d d1 (ptrAt d v) (e * lenAt d v) := fun i hi => by
  have hle := hv.le
  have hc : capAt d v ≠ 0 := by intro h0; rw [h0] at hle; rw [show lenAt d v = 0 by omega] at hi; omega
  obtain ⟨-, -, -, hN, -, -⟩ := hv.own hc
  refine hf _ (hC _ ?_)
  show InRange (ptrAt d v) (blkAt d v e) _
  unfold blkAt
  simp only [hc, ↓reduceIte]
  exact inRange_add hN (by
    have := Nat.mul_le_mul_left e hle
    have e2 : capAt d v * e = e * capAt d v := Nat.mul_comm _ _
    omega)

end

end X86.Pilot.ExecScalarsLink
