module

public import X86.Pilot.LayoutOfFinDefs

/-!
# `cpu::layout::layout_of`: `placements_of`' first loop

`placements_of` collects the committed kappas into a `Vec<usize>` at frame 144 (`CV`: its buffer, fresh at `d0`, and
its words the committed kappas so far) and sums `1 << kappa` (`placed`). Its cuts: the scan's head at column `j`
(`SC`, 375), past the scan (`SX`, 400) and the push of column `j`'s kappa (`P392`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- The committed kappas of the columns below `j`. -/
def cmt (ks : List (Option (BitVec 64))) (j : Nat) : List (BitVec 64) := committed (ks.take j)

theorem cmt_succ {ks : List (Option (BitVec 64))} {j : Nat} (h : j < ks.length) :
    cmt ks (j + 1) = cmt ks j ++ (ks[j]).toList := by
  unfold cmt committed
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.filterMap_append]
  cases ks[j] <;> rfl

theorem placed_append (cs : List (BitVec 64)) (k : BitVec 64) : placed (cs ++ [k]) = placed cs + Mso.pow2 k := by
  unfold placed; rw [List.foldl_append]; rfl

/-- Column `j`'s kappa is `Some v`. -/
def entIs (ks : List (Option (BitVec 64))) (j : Nat) (v : BitVec 64) : Prop := ∀ h : j < ks.length, ks[j] = some v

/-- Column `j` as the kappas' words show it. -/
theorem ks_cases {d : DataMem} {q : BitVec 64} {ks : List (Option (BitVec 64))} (h : KsAt d q ks) {j : Nat}
    (hj : j < ks.length) :
    (cmt ks (j + 1) = cmt ks j ∧ word d (q + BitVec.ofNat 64 (16 * j)) = 0) ∨
      (∃ v, cmt ks (j + 1) = cmt ks j ++ [v] ∧ word d (q + BitVec.ofNat 64 (16 * j)) = 1 ∧
        word d (q + BitVec.ofNat 64 (16 * j + 8)) = v ∧ entIs ks j v) := by
  obtain ⟨e0, e8⟩ := h j hj
  rw [cmt_succ hj]
  cases hk : ks[j] with
  | none => rw [hk] at e0; exact .inl ⟨by simp, e0⟩
  | some v =>
    rw [hk] at e0
    exact .inr ⟨v, rfl, e0, e8 v hk, fun _ => hk⟩

theorem cmt_some {ks : List (Option (BitVec 64))} {j : Nat} {v : BitVec 64} (h : entIs ks j v)
    (hj : j < ks.length) : cmt ks (j + 1) = cmt ks j ++ [v] := by
  rw [cmt_succ hj, h hj]; rfl

theorem cmt_all (ks : List (Option (BitVec 64))) : cmt ks ks.length = committed ks := by
  unfold cmt; rw [List.take_length]

section
variable [AllocModel]

/-- A `Vec<usize>` with capacity `c`, buffer `p`, holding `cs`: dangling for no capacity, else live, data memory,
not wrapping, off the registry, fresh at `d0`, apart from the kappas' block `q`. -/
structure CV (d0 : DataMem) (q : BitVec 64) (c : Nat) (p : BitVec 64) (cs : List (BitVec 64)) (d : DataMem) :
    Prop where
  le : cs.length ≤ c
  c63 : c * 8 < 2 ^ 63
  dang : c = 0 → p = 8#64
  own : c ≠ 0 → p ≠ 0 ∧ live d p = some (c * 8) ∧ Mapped d p (c * 8) ∧ NoWrap p (c * 8) ∧
    Apart p (c * 8) base size ∧ (∀ i < c * 8, d0.get? (p + BitVec.ofNat 64 i) = none) ∧
    Apart p (c * 8) q (16 * nCols)
  val : ∀ i (h : i < cs.length), word d (p + BitVec.ofNat 64 (8 * i)) = cs[i]

variable [XHostV]

/-- What the first loop keeps: block 56's base `d0`, the frame's word 64, the kappas' block `q` and its words, the
vector at frame 144 (capacity, buffer, length) holding `cs`. -/
structure FSk (m : MachineData) (d0 : DataMem) (q : BitVec 64) (cs : List (BitVec 64)) (st : MachineState) :
    Prop where
  rsp : rspOf st.data = F m
  fx : KFix m d0 st
  q0 : ∀ i < 16 * nCols, d0.get? (q + BitVec.ofNat 64 i) = none
  w64 : word st.data.dmem (F m + 64#64) = BitVec.ofNat 64 nCols
  kb : Kb m d0 q st.data.dmem
  ks : KsAt st.data.dmem q (ksOf m)
  cv : CV d0 q (capAt st.data.dmem (F m + 144#64)) (ptrAt st.data.dmem (F m + 144#64)) cs st.data.dmem
  len : lenAt st.data.dmem (F m + 144#64) = cs.length
  r12 : reg st.data .r12 = F m + 144#64
  rbp : reg st.data .rbp = q
  r15 : reg st.data .r15 = q + BitVec.ofNat 64 (16 * nCols)

/-- **The scan's head** (375) at column `j`, `j = nCols` past the last. -/
structure SC (k : Nat) (m : MachineData) (d0 : DataMem) (q : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 375)
  jle : j ≤ nCols
  sf : FSk m d0 q (cmt (ksOf m) j) st
  rcx : reg st.data .rcx = q + BitVec.ofNat 64 (16 * j)
  rbx : reg st.data .rbx = q + BitVec.ofNat 64 (16 * j)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * nCols)
  rsi : reg st.data .rsi = 1#64
  rdx : reg st.data .rdx = placed (cmt (ksOf m) j)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (cmt (ksOf m) j).length
  rax : reg st.data .rax = ptrAt st.data.dmem (F m + 144#64)

/-- **Past the scan** (400): every column's committed kappa collected. -/
structure SX (k : Nat) (m : MachineData) (d0 : DataMem) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 400)
  sf : FSk m d0 q (committed (ksOf m)) st
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * nCols)
  rdx : reg st.data .rdx = placed (committed (ksOf m))
  r13 : reg st.data .r13 = BitVec.ofNat 64 (committed (ksOf m)).length

/-- **The push** (392) of column `j`'s kappa `kk`, the vector with room. -/
structure P392 (k : Nat) (m : MachineData) (d0 : DataMem) (q : BitVec 64) (j : Nat) (kk : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 392)
  jlt : j < nCols
  ent : entIs (ksOf m) j kk
  sf : FSk m d0 q (cmt (ksOf m) j) st
  room : (cmt (ksOf m) j).length < capAt st.data.dmem (F m + 144#64)
  w24 : word st.data.dmem (F m + 24#64) = BitVec.ofNat 64 (16 * nCols)
  rbx : reg st.data .rbx = q + BitVec.ofNat 64 (16 * (j + 1))
  r14 : reg st.data .r14 = kk
  rsi : reg st.data .rsi = 1#64
  rdx : reg st.data .rdx = placed (cmt (ksOf m) j)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (cmt (ksOf m) j).length
  rax : reg st.data .rax = ptrAt st.data.dmem (F m + 144#64)

end

end

end X86.Pilot.LayoutOf
