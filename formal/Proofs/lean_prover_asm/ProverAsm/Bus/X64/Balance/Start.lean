module

public import ProverAsm.Bus.X64.Balance.Kit
public import ProverAsm.Runtime.X64.GotSlots
public import ProverAsm.Runtime.Bytes

/-!
# `leaf::prove_balance`'s start: `BalancePre` is at the cut `c0`

At the function's entry `m0` the machine is at `c0` (`start_at`), entered with `fsz = 2464`: region 0 from 2464
bytes below the entry's RSP to 72 above it, over the return address and the eight stack arguments. The ghosts
(`startG`): `Cut2.entryGot`'s (`entryG`: the fixed ones, the GOT slots' bases 18 to 22), the stack arguments' words
23 to 30.

`BalancePre` gives the regions (`start_facts`): the frame's bytes below the return address are the stack `RtPre`
maps and gives none of to the runtime; the arguments' and the result's are `Regions`'; the GOT slots `RtPre`'s.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance
open ProverAsm.Commit.X64 (toNat_sub_ofNat wfro_of)
open ProverAsm.Bus.X64 (NewBlk)

@[expose] public section

section
variable [Kraken.Labels]

/-- The ghosts at the entry `m0`: `entryG`'s, the stack arguments' words from 23. -/
def startG (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if 23 ≤ j ∧ j < 31 then word m0.dmem (off (rspOf m0) (8 * (j - 22))) else entryG m0 fsz (gotLabs gotSyms) j

/-- The stack arguments' ghosts (23 to 30) are the start's: the arguments' words at the entry. -/
def ArgsG (g : Nat → BitVec 64) (m0 : MachineData) : Prop := ∀ k < 8, g (23 + k) = startG m0 (23 + k)

/-- Across an edge whose ghosts `σ` do not rebind the arguments', they stay the start's. -/
theorem ArgsG.gOf {g : Nat → BitVec 64} {m0 : MachineData} (h : ArgsG g m0) {σ : List (Nat × Sym)} {c : Cut}
    {d : MachineData} {ret : BitVec 64} (hσ : ∀ k < 8, sv σ (23 + k) = .var (23 + k)) :
    ArgsG (gOf σ (c.env g d ret)) m0 := fun k hk => by
  show (sv σ (23 + k)).eval _ = _
  rw [hσ k hk]
  exact h k hk

theorem c0_regions (m0 : MachineData) : c0.regions (startG m0) = startRegions m0 := rfl

theorem startG_low {m0 : MachineData} {j : Nat} (hj : j < 18) : startG m0 j = fixedG m0 fsz j := by
  unfold startG entryG
  split
  · omega
  · split
    · omega
    · rfl

theorem startG_arg {m0 : MachineData} {k : Nat} (hk : k < 8) :
    startG m0 (23 + k) = word m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k)) := by
  unfold startG
  split
  · rw [show 8 * (23 + k - 22) = 8 + 8 * k by omega]
    simp only [off, BitVec.ofNat_add, BitVec.add_assoc]
  · omega

/-- **A stack argument's ghost** is the argument: its word at the entry. -/
theorem arg_toNat {m0 : MachineData} (hmap : Mapped m0.dmem (off (rspOf m0) 8) 64) {k : Nat} (hk : k < 8) :
    (startG m0 (23 + k)).toNat = stackArg m0 (k + 1) := by
  have hm8 : Mapped m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k)) 8 := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hmap _ (by omega)
  have hw := wordAt_of_digits (d := m0.dmem) (a := off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k)) (n := 8)
    (v := (word m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k))).toNat)
    (by rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num]; exact BitVec.isLt _) fun i hi => by
      rw [get?_of_word hm8 hi, byteOf, Nat.pow_mul]
  rw [startG_arg hk, ← hw.2, stackArg, off, off, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 + 8 * k = 8 * (k + 1) by omega]

end

/-- Two addresses with the same value, neither sum wrapping. -/
theorem addr_eq {a b : BitVec 64} {i j : Nat} (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64)
    (h : a.toNat + i = b.toNat + j) : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ ha, toNat_add_ofNat _ _ hb, h]

/-- An address at or past `b` is `b` plus its distance. -/
theorem eq_add_dist {b p : BitVec 64} (h : b.toNat ≤ p.toNat) : p = b + BitVec.ofNat 64 (p.toNat - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := p.isLt; omega)]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- `Regions` of a prefix of the regions. -/
theorem regions_left {σ : RtState} {m : MachineData} {S : Nat} {l1 l2 : List (BitVec 64 × Nat)}
    (h : Regions σ m S (l1 ++ l2)) : Regions σ m S l1 :=
  ⟨fun r hr => h.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp h.2).1⟩

/-- What the start needs of `BalancePre`. -/
theorem pre_frame (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    m0.df = false ∧ RtPre rt S σ0 m0 ∧ Mapped m0.dmem (reg m0 .rdi) 120 ∧ (rspOf m0).toNat + 72 ≤ 2 ^ 64 ∧
      Mapped m0.dmem (off (rspOf m0) 8) 64 ∧ Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) ::
        (a.ps.regions (BitVec.ofNat 64 (stackArg m0 8)) ++ balanceBlocks m0 a ++
          ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata)) := by
  obtain ⟨hdf, -, hrt, -, hmapR, h72, hmapA, -, -, -, -, -, -, -, -, -, hreg, -⟩ := h
  exact ⟨hdf, hrt, hmapR, h72, hmapA, regions_left hreg⟩

/-- The stack arguments' facts `Regions` gives. -/
theorem args_facts {rs : List (BitVec 64 × Nat)} (h : Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: rs)) :
    OffStack m0 S (off (rspOf m0) 8) 64 ∧ (∀ i < 64, ¬σ0.own (off (off (rspOf m0) 8) i)) ∧
      GotApart (off (rspOf m0) 8) 64 :=
  h.1 _ List.mem_cons_self

/-- The result's facts `Regions` gives. -/
theorem res_facts {rs : List (BitVec 64 × Nat)}
    (h : Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: rs)) :
    OffStack m0 S (reg m0 .rdi) 120 ∧ (∀ i < 120, ¬σ0.own (off (reg m0 .rdi) i)) ∧ GotApart (reg m0 .rdi) 120 :=
  h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The stack arguments are apart from the result. -/
theorem args_res {rs : List (BitVec 64 × Nat)}
    (h : Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: rs)) :
    Apart (off (rspOf m0) 8) 64 (reg m0 .rdi) 120 :=
  (List.pairwise_cons.mp h.2).1 _ List.mem_cons_self

/-- The GOT slots of `gotSyms`, as the loader's, apart from the result and the stack arguments. -/
theorem pre_got (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    GotAt m0 S [(reg m0 .rdi, 120), (off (rspOf m0) 8, 64)] gotSyms ∧
      ∀ l ∈ gotSyms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, hrt, -, h72, -, hreg⟩ := pre_frame h
  obtain ⟨-, -, hgA⟩ := args_facts hreg
  obtain ⟨⟨hnwR, -⟩, -, hgR⟩ := res_facts hreg
  have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine hrt.gotAt (by decide) fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hnwR, show 0 < 120 by decide, hgR⟩
  · exact ⟨by unfold NoWrap; rw [hargs]; omega, show 0 < 64 by decide, hgA⟩

/-- **The start's regions**: each does not wrap, is data memory and none of the outer memory; they are pairwise
apart. -/
theorem start_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) :
    (∀ x ∈ startRegions m0, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧
      ∀ i < x.2, ¬Out σ0 S pool wp T sc a m0 (x.1 + BitVec.ofNat 64 i)) ∧
    (startRegions m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hgot, hgown⟩ := pre_got h
  obtain ⟨-, hrt, hmapR, h72, hmapA, hreg⟩ := pre_frame h
  obtain ⟨-, hownA, -⟩ := args_facts hreg
  obtain ⟨⟨hnwR, hapR⟩, hownR, -⟩ := res_facts hreg
  have hAR := args_res hreg
  obtain ⟨⟨hS0, hS1, hstk⟩, -, -, hscr, -, -⟩ := hrt
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have hlf : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  unfold Apart at hapR hAR
  rw [hlo] at hapR
  rw [hargs] at hAR
  unfold NoWrap at hnwR
  -- a byte of a start region, neither the runtime's nor below the frame, is not outer memory
  have hout : ∀ p : BitVec 64, ¬σ0.own p → ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - fsz) →
      InRegions (startRegions m0) p → ¬Out σ0 S pool wp T sc a m0 p := fun p ho hb hin hp => by
    rcases hp with hp | hi | ⟨-, hn⟩
    · exact ho hp
    · exact hb (by rw [inRange_iff (by rw [hlo]; omega), hlo] at hi; omega)
    · exact hn hin
  refine ⟨fun x hx => ?_, ?_⟩
  · suffices key : NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2, ¬σ0.own (x.1 + BitVec.ofNat 64 i) ∧
        ¬((rspOf m0).toNat - S ≤ (x.1 + BitVec.ofNat 64 i).toNat ∧
          (x.1 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - fsz) by
      refine ⟨key.1, key.2.1, fun i hi => hout _ (key.2.2 i hi).1 (key.2.2 i hi).2 ⟨x, hx, ?_⟩⟩
      have := key.1
      unfold NoWrap at this
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    have hout : ∀ p : BitVec 64, ¬σ0.own p → ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - fsz) →
        ¬σ0.own p ∧ ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - fsz) := fun _ a b => ⟨a, b⟩
    simp only [startRegions, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨l, hl, rfl⟩ <;> dsimp only
    · -- the frame
      have hp : ∀ i < fsz + 72, (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - fsz + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hlf]
      refine ⟨by unfold NoWrap; rw [hlf]; omega, fun i hi => ?_, fun i hi => hout _ ?_ (by rw [hp i hi]; omega)⟩
      · by_cases hi8 : i < fsz + 8
        · rw [addr_eq (b := rspOf m0 - BitVec.ofNat 64 S) (j := S - fsz + i) (by omega) (by omega)
            (by rw [hlf, hlo]; omega)]
          exact hstk _ (by omega)
        · rw [addr_eq (b := off (rspOf m0) 8) (j := i - fsz - 8) (by omega) (by omega) (by rw [hlf, hargs]; omega)]
          exact hmapA _ (by omega)
      · by_cases hi8 : i < fsz + 8
        · exact hscr _ (by unfold scratchRet; rw [inRange_iff (by rw [hlo]; omega), hlo, hp i hi]; omega)
        · rw [addr_eq (b := off (rspOf m0) 8) (j := i - fsz - 8) (by omega) (by omega) (by rw [hlf, hargs]; omega)]
          exact hownA _ (by omega)
    · -- the result
      have hp : ∀ i < 120, (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i := fun i hi =>
        toNat_add_ofNat _ _ (by omega)
      exact ⟨hnwR, hmapR, fun i hi => hout _ (hownR i hi) (by rw [hp i hi]; omega)⟩
    · -- a GOT slot
      obtain ⟨-, hnw, hapS, -⟩ := hgot.1 l hl
      unfold Apart at hapS
      unfold NoWrap at hnw
      rw [hlo] at hapS
      exact ⟨hnw, hgot.mapped hl, fun i hi => hout _ (hgown l hl i hi)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩
  · simp only [startRegions, List.pairwise_cons, List.mem_cons, List.mem_map, forall_eq_or_imp,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.pairwise_map]
    refine ⟨⟨by unfold Apart; rw [hlf]; omega, fun l hl => ?_⟩, fun l hl => ?_, hgot.2.imp id⟩
    · obtain ⟨-, -, hapS, hap⟩ := hgot.1 l hl
      have hapA := hap _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at hapA
      unfold Apart at hapS hapA ⊢
      rw [hlo] at hapS
      rw [hargs] at hapA
      rw [hlf]
      omega
    · obtain ⟨-, -, -, hap⟩ := hgot.1 l hl
      have hapR' := hap _ List.mem_cons_self
      dsimp only at hapR'
      unfold Apart at hapR' ⊢
      omega

/-- **The start's regions for a call**: none of the runtime's; the result and the GOT slots off the entry's stack. -/
theorem start_regions_ok (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (startRegions m0)[r]? = some (b, n) →
      ∀ i < n, ¬σ0.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
  intro r b n hr i hi
  have hx := (start_facts h hS).1 _ (List.mem_of_getElem? hr)
  refine ⟨fun ho => hx.2.2 i hi (.inl ho), ?_⟩
  obtain ⟨-, hrt, -, -, -, hreg⟩ := pre_frame h
  match r, hr with
  | 0, _ => exact .inl rfl
  | 1, hr =>
    simp only [startRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨⟨hnw, hap⟩, -, -⟩ := res_facts hreg
    have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [toNat_sub_ofNat hS0] at hap
    refine .inr fun hs => ?_
    unfold scratchRet at hs
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; have := hrt.1.2.1; omega), toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by omega)] at hs
    omega
  | j + 2, hr =>
    simp only [startRegions, List.getElem?_cons_succ, List.getElem?_map] at hr
    obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hl' : l ∈ gotSyms := List.mem_of_getElem? hl
    exact .inr (hrt.2.2.2.2.2 l (List.Sublist.subset (by decide) hl') i hi)

/-- **A byte is not outer memory** when it is none of the runtime's, of the scratches', of the pool's, of the
`ProverState`'s, off the stack and data memory at the entry. -/
theorem not_out_of {p : BitVec 64} (hown : ¬σ0.own p) (hsc : ¬InRegions (sc.regions T) p)
    (hpool : ¬PoolMem pool wp T m0.dmem p) (hps : ¬InRegions (a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))) p)
    (hret : ¬scratchRet m0 S p) (hmap : (m0.dmem.get? p).isSome) :
    ¬Out σ0 S pool wp T sc a m0 p := by
  have hS : ∀ n ≤ S + 8, ¬InRange (rspOf m0 - BitVec.ofNat 64 S) n p := fun n hn hi =>
    hret (Nat.lt_of_lt_of_le hi hn)
  rintro (ho | hi | ⟨hd | hd, -⟩)
  · exact hown ho
  · exact hS _ (by omega) hi
  swap
  · exact hps hd
  · rcases hd with hs | ho | hu | hpm | (⟨i, hi, hin⟩ | ho | hu)
    · exact hS _ (by omega) hs
    · exact hown ho
    · rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hmap; cases hmap
    · exact hpool hpm
    · refine hsc ?_
      rcases hin with hc | hl
      · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
    · exact hown ho
    · rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hmap; cases hmap

/-- **An input is not outer memory**: none of the runtime's, off the stack, none of the scratches', mapped, none
of the pool's. -/
theorem input_not_out (h : BalancePre rt S σ0 T pool wp cell sc a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬Out σ0 S pool wp T sc a m0 p := by
  obtain ⟨hrs, hown, hsc, hpool, hret, hmap⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp
  exact not_out_of hown hsc hpool (fun ⟨r, hr, hq⟩ =>
    hrs ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hq⟩) hret hmap

/-- The start's regions are nonempty. -/
theorem start_pos {x : BitVec 64 × Nat} (hx : x ∈ startRegions m0) : 0 < x.2 := by
  simp only [startRegions, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨l, -, rfl⟩ <;> simp

/-- **A block the runtime handed out is apart from the start's regions**: its bytes were the runtime's or not data
memory at the entry, theirs data memory and none of the runtime's. -/
theorem new_apart (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {σ1 : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ1 d b n) (hn : 0 < n) {r : Nat} {b2 : BitVec 64} {n2 : Nat}
    (hr : (startRegions m0)[r]? = some (b2, n2)) : Apart b n b2 n2 := by
  have hx := (start_facts h hS).1 _ (List.mem_of_getElem? hr)
  have hn2 := start_pos (List.mem_of_getElem? hr)
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases (hb.2.2 i hi).1 with ho | hu
  · rw [hj'] at ho
    exact hx.2.2 j hj (.inl ho)
  · rw [hj'] at hu
    have := hx.2.1 j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The function's start is at `c0`**: from `BalancePre` with at least the frame's bytes of stack, at the
function's address (`c0.i = 0` of code placed at `k`), entered from `m0` with `fsz = 2464`, the ghosts `startG m0`,
any facts `P` that hold at the start. -/
theorem start_at {k : Nat} (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (startG m0) m0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c0 P (startG m0) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  obtain ⟨hf, hpw⟩ := start_facts h hS
  obtain ⟨hgot, -⟩ := pre_got h
  obtain ⟨-, hrt, -, h72, hmapA, -⟩ := pre_frame h
  have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
  have hstk := hrt.1.2.2
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have hlf : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hreg : (c0.envAt k (startG m0) m0).regions = startRegions m0 := rfl
  have hwf : (c0.envAt k (startG m0) m0).WFRo := by
    refine wfro_of (fun x hx => ?_) (fun x hx => ?_) (by rw [hreg]; exact hpw)
    · rw [hreg] at hx; exact (hf x hx).1
    · rw [hreg] at hx; exact (hf x hx).2.1
  have hb : startG m0 17 + BitVec.ofNat 64 fsz = rspOf m0 := by
    rw [startG_low (by decide)]
    exact BitVec.sub_add_cancel _ _
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    rw [addr_eq (b := rspOf m0 - BitVec.ofNat 64 S) (j := S + i) (by omega) (by omega) (by rw [hlo]; omega)]
    exact hstk _ (by omega)
  have hfix : Fixed m0 fsz (startG m0) :=
    ⟨fun r => (startG_low (by cases r <;> decide)).trans (fixedG_reg m0 fsz r), startG_low (by decide), hb⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_)
    (fun p hp => (by rw [show c0.aliases = [] from rfl] at hp; cases hp))
    (fun p hp => (by rw [show c0.vregs = [] from rfl] at hp; cases hp))
    (fun p hp => (by rw [show c0.bounds = [] from rfl] at hp; cases hp)), Kept.refl _,
    SameOutside.refl _ _, fun r b n hr _ => (hf _ (List.mem_of_getElem? (c0_regions m0 ▸ hr))).2.2,
    fun r hr => (by rw [show c0.born = [] from rfl] at hr; cases hr), hP⟩
  · -- the registers: RSP the frame's top, RDI the result, the others their values
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    dsimp only
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (fsz : Int)).eval _
      rw [eval_ptr (sz := fsz + 72) rfl fsz, hb]
    by_cases hd : r = .rdi
    · subst hd
      show m0.regs.get64 .rdi = (Sym.ptr 1 ((0 : Nat) : Int)).eval _
      rw [eval_ptr (sz := 120) rfl 0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    have hne : (r == Reg64.rsp) = false := by cases r <;> first | exact absurd rfl hr | rfl
    have hnone : findVar r.idx ([(5, 120)] ++ List.mapIdx (fun j q => (18 + j, q.2)) (gotLabs gotSyms)) = none := by
      cases r <;> first | exact absurd rfl hr | exact absurd rfl hd | rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    split
    · rename_i j hj
      rw [hnone] at hj
      cases hj
    show m0.regs.get64 r = startG m0 r.idx
    rw [startG_low (by cases r <;> decide)]
    exact (fixedG_reg m0 fsz r).symm
  · -- the words: the return address, the GOT slots', the stack arguments'
    simp only [c0, Cut2.entryGot, Cut2.entry, List.mem_cons, List.mem_append] at hw
    rcases hw with (rfl | hw) | hw
    · show m0.dmem.get? (startG m0 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (startG m0 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
      exact get?_of_word hmap hi
    · simp only [gotWords, gotSyms, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      have hs : ∀ l ∈ gotSyms, ∀ i < 8, m0.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
          some (byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl i hi => by
        rw [Nat.zero_add]; exact hgot.byte hl hi
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hs "malloc" (by decide) i hi
      · exact hs "free" (by decide) i hi
      · exact hs "memcpy" (by decide) i hi
      · exact hs "memset" (by decide) i hi
      · exact hs "syscall" (by decide) i hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj8 := List.mem_range.mp hj
      replace hi : i < 8 := hi
      show m0.dmem.get? (startG m0 17 + BitVec.ofNat 64 (fsz + 8 + 8 * j + i)) =
        some (byteOf (startG m0 (23 + j)) i)
      have hm8 : Mapped m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * j)) 8 := fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmapA _ (by omega)
      rw [startG_arg hj8, startG_low (by decide),
        addr_eq (b := off (rspOf m0) 8 + BitVec.ofNat 64 (8 * j)) (j := i) (by rw [fixedG_17]; omega)
          (by rw [toNat_add_ofNat _ _ (by omega), hargs]; omega)
          (by rw [fixedG_17, toNat_add_ofNat _ _ (by omega), hargs, hlf]; omega)]
      exact get?_of_word hm8 hi
  · -- the labels: the GOT slots'
    simp only [c0, Cut2.entryGot, Cut2.entry, gotLabs, gotSyms, List.map_cons, List.map_nil,
      List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
where
  fixedG_17 {m0 : MachineData} : (fixedG m0 fsz 17).toNat = (rspOf m0 - BitVec.ofNat 64 fsz).toNat := rfl

end

end

end ProverAsm.Bus.X64.Balance
