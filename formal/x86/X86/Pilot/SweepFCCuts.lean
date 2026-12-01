module

public import X86.Pilot.SweepFCPush

/-!
# `cpu::finish_claims`: the cuts

The points the proof joins at: the bus loop's head (`At31`), a table's head (`At50`), a column's (`At56`), a table's
end (`At73`), a public-input claim's (`At97`, the `F128` vector of `pi_point` described by `PiOk`). Each holds the
frame's words (`CallFrame`, the other words as tables), the registers, and `Mem` over the claims pushed so far as the
model lists them; and the model's lists one step longer (`busL_succ`, `rowL_succ`, `tabL_succ`, `piL_succ`).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

theorem busL_succ (m : MachineData) (j : Nat) : busL m (j + 1) = busL m j ++ [busC m j] := by
  unfold busL
  rw [List.range_succ, List.map_append, List.map_singleton]

theorem rowL_succ (m : MachineData) (t i : Nat) :
    rowL m t (i + 1) = rowL m t i ++ (if skipC (baseT t + i) then [] else [tabC m t (baseT t + i)]) := by
  unfold rowL
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  cases h : skipC (baseT t + i) <;> simp [h]

theorem tabL_succ (m : MachineData) (t : Nat) : tabL m (t + 1) = tabL m t ++ rowL m t (widthT t) := by
  unfold tabL
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem piL_succ (m : MachineData) (j : Nat) : piL m (j + 1) = piL m j ++ [piC m j] := by
  unfold piL
  rw [List.range_succ, List.map_append, List.map_singleton]

theorem rowL_len (m : MachineData) (t i : Nat) : (rowL m t i).length ≤ i := by
  unfold rowL
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)

theorem tabL_len (m : MachineData) : ∀ t, (tabL m t).length ≤ 92 * t
  | 0 => by simp [tabL]
  | t + 1 => by
    rw [tabL_succ, List.length_append]
    have h1 := tabL_len m t
    have h2 := rowL_len m t (widthT t)
    have h3 : widthT t ≤ 92 := by
      unfold widthT tableWidths
      rcases t with _ | _ | _ | _ | _ | _ | t <;> simp
    omega

theorem busL_len (m : MachineData) (j : Nat) : (busL m j).length = j := by simp [busL]
theorem piL_len (m : MachineData) (j : Nat) : (piL m j).length = j := by simp [piL]

/-- The pushed claims' count bound `pushStep` asks. -/
theorem len_ok {ps : List (CE × BitVec 64)} {m : MachineData} {t i j : Nat} (hb : bnOf m ≤ 2 ^ 40)
    (ht : t ≤ 6) (hi : i ≤ 92) (hj : j ≤ 2)
    (h : ps.map Prod.fst = busL m (bnOf m) ++ tabL m t ++ rowL m t i ++ piL m j) : ps.length ≤ 2 ^ 41 := by
  have := congrArg List.length h
  rw [List.length_map, List.length_append, List.length_append, List.length_append, busL_len, piL_len] at this
  have := tabL_len m t
  have := rowL_len m t i
  omega

variable [AllocModel] [XHostV]

/-- The bus loop's head at claim `j`. -/
structure At31 (k : Nat) (m0 : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * j)
  rbp : reg st.data .rbp = bcOf m0
  r12 : reg st.data .r12 = lOf m0
  r13 : reg st.data .r13 = BitVec.ofNat 64 (16 * bnOf m0)
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : j < bnOf m0
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) (wsT m0 ++ wsB m0)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 j ∧ Mem m0 ps st.data.dmem

/-- Table `t`'s head. -/
structure At50 (k : Nat) (m0 : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 50)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = lOf m0
  r13 : reg st.data .r13 = BitVec.ofNat 64 t
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : t < 6
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) (wsT m0)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 t ∧ Mem m0 ps st.data.dmem

/-- Table `t`'s column `baseT t + i`. -/
structure At56 (k : Nat) (m0 : MachineData) (t i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (baseT t + i)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (widthT t - i)
  r12 : reg st.data .r12 = lOf m0
  r13 : reg st.data .r13 = BitVec.ofNat 64 t
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : t < 6
  li : i < widthT t
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) (wsT m0)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 t ++ rowL m0 t i ∧
    Mem m0 ps st.data.dmem

/-- Table `t`'s end. -/
structure At73 (k : Nat) (m0 : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 73)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = lOf m0
  r13 : reg st.data .r13 = BitVec.ofNat 64 t
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : t < 6
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) (wsT m0)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 (t + 1) ∧
    Mem m0 ps st.data.dmem

/-- `pi_point`'s vector: capacity `cw` (at least `n_vars`), its block `p` fresh at the entry, live, its first
`16 n_vars` bytes `piPt`, apart from the claims' block. -/
structure PiOk (m0 : MachineData) (p cw : BitVec 64) (d : DataMem) : Prop where
  cap : nvOf m0 ≤ cw.toNat
  capOk : cw.toNat * 16 < 2 ^ 63
  nz : p ≠ 0
  fresh : ∀ i < cw.toNat * 16, m0.dmem.get? (p + BitVec.ofNat 64 i) = none
  mp : Mapped d p (cw.toNat * 16)
  nw : NoWrap p (cw.toNat * 16)
  g : Apart p (cw.toNat * 16) base size
  lv : live d p = some (cw.toNat * 16)
  pt : bytesOf d p (16 * nvOf m0) = piPt m0
  av : capAt d (hv m0) ≠ 0 → Apart p (cw.toNat * 16) (ptrAt d (hv m0)) (capAt d (hv m0) * 32)

/-- The public-input claims' loop at turn `j`. -/
structure At97 (k : Nat) (m0 : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 97)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = nvW m0
  r13 : reg st.data .r13 = hv m0
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : j < 2
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) [(16, word st.data.dmem (B m0 + BitVec.ofNat 64 16)),
    (104, reg st.data .rbx), (112, 0), (120, 1)]
  pi : PiOk m0 (reg st.data .rbx) (word st.data.dmem (B m0 + BitVec.ofNat 64 16)) st.data.dmem
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 6 ++ piL m0 j ∧
    Mem m0 ps st.data.dmem ∧ ∀ c ∈ ps, c.1.n ≠ 0 →
      Apart (reg st.data .rbx) ((word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16) c.2 (16 * c.1.n)

end

end X86.Pilot.SweepFC
