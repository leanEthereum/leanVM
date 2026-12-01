module

public import X86.Pilot.ExecScalarsRowGrow2
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the row's copy

`McAt` (893): back from `memcpy(ptr + 4 len, Fr + 512, 12 + 4 n)`, relative to the copy's cut: the callees' stack and
the destination written, the row's `u32`s there. `tr_app`: the trace after the row appended and the length written.
-/

namespace X86.Pilot.ExecScalarsRowCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs

@[expose] public section

/-- Equal bytes, mapped, agree byte by byte. -/
theorem get_of_bytesOf {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hm : Mapped d a n) (hm' : Mapped d' a' n) {j : Nat} (hj : j < n) :
    d'.get? (a' + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm j hj)
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (hm' j hj)
  have hb := congrArg (fun l => l[j]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hj, Option.map_some, hy, hy',
    Option.getD_some, Option.some.injEq] at hb
  rw [hy, hy', hb]

/-- The first `a + b` `u32`s: the first `a`, then `b` from `4 a`. -/
theorem u32s_add (d : DataMem) (p : BitVec 64) (a b : Nat) :
    u32s d p (a + b) = u32s d p a ++ (List.range b).map fun i => u32 d (at' p (4 * (a + i))) := by
  unfold u32s
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- Function update at `t` of the rows. -/
theorem rows_upd {f g : Nat → List Nat} {t : Nat} {v : List Nat} (h : ∀ u, u ≠ t → g u = f u) (ht : g t = v) :
    g = upd f t v := by
  funext u
  unfold upd
  by_cases hu : u = t
  · subst hu; simp [ht]
  · simp [hu, h u hu]

variable [AllocModel]

/-- The copy's destination: `ptr + 4 len` of row `t`'s vector. -/
def dstA (d : DataMem) (m : MachineData) (t len : Nat) : BitVec 64 := at' (ptrAt d (tv (Fr m) t)) (4 * len)

variable [XHostV]

section
variable {S : Sem} (GR : GRep S)

/-- **Back from `memcpy`** (893), from the copy's cut `st0`. -/
structure McAt (k : Nat) (m : MachineData) (s : StW S.G) (r : ArmR S) (st0 st : MachineState) : Prop where
  cp : CpAt GR k m s r st0
  pc : st.pc = Host.addrOf (k + 893)
  same : SameOutside st0.data.dmem st.data.dmem fun q =>
    WinM m q ∨ InRange (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length) (12 + 4 * rowW r.1) q
  kept : Kept st0.data.dmem st.data.dmem
  df : st.data.df = st0.data.df
  rsp : rspOf st.data = Fr m
  rbp : reg st.data .rbp = BitVec.ofNat 64 r.2.2.2.2.2
  r12 : reg st.data .r12 = BitVec.ofNat 64 (3 + rowW r.1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (s.tr.rows r.1).length
  r14 : reg st.data .r14 = at' (Fr m) (736 + 24 * r.1)
  copy : ∀ i < 3 + rowW r.1,
    u32 st.data.dmem (at' (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length) (4 * i)) = (rowL s r).getD i 0

end

end

end X86.Pilot.ExecScalarsRowCopy
