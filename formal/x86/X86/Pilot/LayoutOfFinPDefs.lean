module

public import X86.Pilot.LayoutOfFinE
public import X86.Pilot.LayoutOfFinMsoDefs

/-!
# `cpu::layout::layout_of`: the placements' loop and the frees, their cuts

The model's placements entry by entry (`placeFrom_get`). The blocks the end owns: the kappas' (`Kb`, `KsAt`), the
committed vector's (`CV`), the offsets' (`OBk`), the placements' (`PB`), each fresh at the base `d0`; the placements
below `j` written (`PW`). The cuts: back from `__rust_alloc` (`A426`), the loop's head at column `j` (`PLk`), a
committed column (`P443`), past the loop (`D463`), back from each `free` (`D473`, `D478`, `D483`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-! ## The model's placements -/

theorem placeFrom_length (offs : Nat → BitVec 64) :
    ∀ (ks : List (Option (BitVec 64))) (c : Nat), (placeFrom offs ks c).length = ks.length
  | [], _ => rfl
  | some _ :: ks, c => by simp only [placeFrom, List.length_cons, placeFrom_length offs ks]
  | none :: ks, c => by simp only [placeFrom, List.length_cons, placeFrom_length offs ks]

/-- The placement of column `i` from the `c`-th committed column on. -/
def placeAt (offs : Nat → BitVec 64) (e : Option (BitVec 64)) (c : Nat) : BitVec 64 × BitVec 64 :=
  match e with
  | some k => (k, offs c)
  | none => (BitVec.allOnes 64, 0)

theorem placeFrom_get (offs : Nat → BitVec 64) :
    ∀ (ks : List (Option (BitVec 64))) (c i : Nat) (h : i < (placeFrom offs ks c).length),
      (placeFrom offs ks c)[i] = placeAt offs (ks[i]'(by rw [placeFrom_length] at h; exact h))
        (c + (committed (ks.take i)).length)
  | [], _, _, h => absurd h (by simp [placeFrom])
  | some k :: ks, c, 0, _ => by simp [placeFrom, placeAt, committed]
  | none :: ks, c, 0, _ => by simp [placeFrom, placeAt]
  | some k :: ks, c, i + 1, h => by
    simp only [placeFrom, List.getElem_cons_succ]
    rw [placeFrom_get offs ks (c + 1) i]
    simp only [List.take_succ_cons, committed, List.filterMap_cons, id, List.length_cons]
    congr 1; omega
  | none :: ks, c, i + 1, h => by
    simp only [placeFrom, List.getElem_cons_succ]
    rw [placeFrom_get offs ks c i]
    simp only [List.take_succ_cons, committed, List.filterMap_cons, id]

theorem placements_length (ks : List (Option (BitVec 64))) : (placements ks).length = ks.length :=
  placeFrom_length _ ks 0

/-- **The model's placement of column `i`.** -/
theorem placements_get (ks : List (Option (BitVec 64))) (i : Nat) (h : i < (placements ks).length) :
    (placements ks)[i] = placeAt (offsets (committed ks)).offs (ks[i]'(by rw [placements_length] at h; exact h))
      (cmt ks i).length := by
  have := placeFrom_get (offsets (committed ks)).offs ks 0 i h
  rw [Nat.zero_add] at this
  exact this

section
variable [AllocModel]

/-- The offsets' block `ob`: 752 bytes, live, fresh at `d0`, apart from the kappas' and the committed vector's
blocks; its words the model's offsets over `cs`. -/
structure OBk (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (cs : List (BitVec 64)) (ob : BitVec 64) (d : DataMem) :
    Prop where
  ne : ob ≠ 0
  lv : live d ob = some 752
  map : Mapped d ob 752
  nw : NoWrap ob 752
  rg : Apart ob 752 base size
  f0 : ∀ i < 752, d0.get? (ob + BitVec.ofNat 64 i) = none
  aq : Apart ob 752 q (16 * nCols)
  ac : cc ≠ 0 → Apart ob 752 cb (cc * 8)
  val : ∀ j < cs.length, word d (ob + BitVec.ofNat 64 (8 * j)) = (offsets cs).offs j

/-- The placements' block `pb`: 2528 bytes, live, fresh at `d0`, apart from the other three. -/
structure PB (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (ob pb : BitVec 64) (d : DataMem) : Prop where
  ne : pb ≠ 0
  lv : live d pb = some 2528
  map : Mapped d pb 2528
  nw : NoWrap pb 2528
  rg : Apart pb 2528 base size
  f0 : ∀ i < 2528, d0.get? (pb + BitVec.ofNat 64 i) = none
  aq : Apart pb 2528 q (16 * nCols)
  ao : Apart pb 2528 ob 752
  ac : cc ≠ 0 → Apart pb 2528 cb (cc * 8)

/-- The placements `ps` below `j` written at `pb`. -/
def PW (d : DataMem) (pb : BitVec 64) (ps : List (BitVec 64 × BitVec 64)) (j : Nat) : Prop :=
  ∀ i (h : i < ps.length), i < j → word d (pb + BitVec.ofNat 64 (16 * i)) = ps[i].1 ∧
    word d (pb + BitVec.ofNat 64 (16 * i + 8)) = ps[i].2

/-- The end's three first blocks: the kappas', the committed vector's (capacity `cc`, buffer `cb`), the offsets'. -/
structure EB (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (ob : BitVec 64) (d : DataMem) :
    Prop where
  kb : Kb m d0 q d
  ks : KsAt d q (ksOf m)
  cv : CV d0 q cc cb (committed (ksOf m)) d
  obk : OBk d0 q cb cc (committed (ksOf m)) ob d

/-- `log2_ceil(total)`, `stack_offsets`' second result. -/
def lgOf (m : MachineData) : BitVec 64 := Mso.log2Ceil (offsets (committed (ksOf m))).tot

variable [XHostV]

/-- **Back from `__rust_alloc`** (426), RAX the placements' block. -/
structure A426 (k : Nat) (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (ob : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 426)
  rsp : rspOf st.data = F m
  ke : KE m d0 st
  q0 : ∀ i < 16 * nCols, d0.get? (q + BitVec.ofNat 64 i) = none
  eb : EB m d0 q cb cc ob st.data.dmem
  pbk : PB d0 q cb cc ob (reg st.data .rax) st.data.dmem
  w16 : word st.data.dmem (F m + 16#64) = placed (committed (ksOf m))
  w24 : word st.data.dmem (F m + 24#64) = lgOf m
  w64 : word st.data.dmem (F m + 64#64) = BitVec.ofNat 64 nCols
  w72 : word st.data.dmem (F m + 72#64) = BitVec.ofNat 64 94
  w144 : capAt st.data.dmem (F m + 144#64) = cc
  rbx : reg st.data .rbx = BitVec.ofNat 64 94
  rbp : reg st.data .rbp = q
  r12 : reg st.data .r12 = cb
  r13 : reg st.data .r13 = ob
  r14 : reg st.data .r14 = BitVec.ofNat 64 8
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nCols)

/-- What the placements' loop keeps, `j` columns done. -/
structure PLB (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (ob pb : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  rsp : rspOf st.data = F m
  ke : KE m d0 st
  q0 : ∀ i < 16 * nCols, d0.get? (q + BitVec.ofNat 64 i) = none
  eb : EB m d0 q cb cc ob st.data.dmem
  pbk : PB d0 q cb cc ob pb st.data.dmem
  pw : PW st.data.dmem pb (placements (ksOf m)) j
  w16 : word st.data.dmem (F m + 16#64) = placed (committed (ksOf m))
  w64 : word st.data.dmem (F m + 64#64) = BitVec.ofNat 64 nCols
  w144 : capAt st.data.dmem (F m + 144#64) = cc
  w504 : word st.data.dmem (F m + 504#64) = BitVec.ofNat 64 nCols
  w512 : word st.data.dmem (F m + 512#64) = pb
  rax : reg st.data .rax = pb
  rbx : reg st.data .rbx = lgOf m
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rdx : reg st.data .rdx = ob + BitVec.ofNat 64 752
  rsi : reg st.data .rsi = ob + BitVec.ofNat 64 (8 * (cmt (ksOf m) j).length)
  rbp : reg st.data .rbp = q
  r10 : reg st.data .r10 = BitVec.ofNat 64 94
  r12 : reg st.data .r12 = cb
  r13 : reg st.data .r13 = ob
  r14 : reg st.data .r14 = BitVec.ofNat 64 (8 + 16 * j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 nCols

/-- **The placements' loop head** (438) at column `j`. -/
def PLk (k : Nat) (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (ob pb : BitVec 64) (j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 438) ∧ j < nCols ∧ PLB m d0 q cb cc ob pb j st

/-- **A committed column** (443), its kappa `kk`. -/
def P443 (k : Nat) (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (ob pb : BitVec 64) (j : Nat)
    (kk : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 443) ∧ j < nCols ∧ entIs (ksOf m) j kk ∧ (cmt (ksOf m) j).length < 94 ∧
    PLB m d0 q cb cc ob pb j st

/-- **Past the loop** (463). -/
def D463 (k : Nat) (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (ob pb : BitVec 64)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 463) ∧ PLB m d0 q cb cc ob pb nCols st

/-- What the frees keep: the base, the placements' `Vec` at frame 240 (its pointer and length) over the block `pb`,
`placed` at 16, RBX `log2_ceil(total)`. -/
structure DB (m : MachineData) (d0 : DataMem) (pb : BitVec 64) (st : MachineState) : Prop where
  ke : KE m d0 st
  pf0 : ∀ i < 2528, d0.get? (pb + BitVec.ofNat 64 i) = none
  pmap : Mapped st.data.dmem pb 2528
  plv : live st.data.dmem pb = some 2528
  pne : pb ≠ 0
  pnw : NoWrap pb 2528
  prg : Apart pb 2528 base size
  pw : PW st.data.dmem pb (placements (ksOf m)) nCols
  w16 : word st.data.dmem (F m + 16#64) = placed (committed (ksOf m))
  w248 : word st.data.dmem (F m + 248#64) = pb
  w256 : word st.data.dmem (F m + 256#64) = BitVec.ofNat 64 nCols
  rbx : reg st.data .rbx = lgOf m

/-- **Back from the offsets' `free`** (473). -/
structure D473 (k : Nat) (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (pb : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 473)
  rsp : rspOf st.data = F m
  db : DB m d0 pb st
  kb : Kb m d0 q st.data.dmem
  cv : CV d0 q cc cb (committed (ksOf m)) st.data.dmem
  apq : Apart pb 2528 q (16 * nCols)
  apc : cc ≠ 0 → Apart pb 2528 cb (cc * 8)
  w64 : word st.data.dmem (F m + 64#64) = BitVec.ofNat 64 nCols
  w144 : capAt st.data.dmem (F m + 144#64) = cc
  rbp : reg st.data .rbp = q
  r12 : reg st.data .r12 = cb

/-- **Back from the committed vector's `free`** (478). -/
structure D478 (k : Nat) (m : MachineData) (d0 : DataMem) (q pb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 478)
  rsp : rspOf st.data = F m
  db : DB m d0 pb st
  kb : Kb m d0 q st.data.dmem
  apq : Apart pb 2528 q (16 * nCols)
  w64 : word st.data.dmem (F m + 64#64) = BitVec.ofNat 64 nCols
  rbp : reg st.data .rbp = q

/-- **Back from the kappas' `free`** (483). -/
def D483 (k : Nat) (m : MachineData) (d0 : DataMem) (pb : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 483) ∧ rspOf st.data = F m ∧ DB m d0 pb st

end

end

end X86.Pilot.LayoutOf
