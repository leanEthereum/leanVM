module

public import X86.Pilot.SweepADProgram
public import X86.Pilot.NodeAggCallees
public import X86.Pilot.ByteVecKit

/-!
# `aggregate_deferred_claims` as the node assumes it

`NodeAggCallees.BatchH` states the callee as `CPost` over the model `F.batch`. `cpost_of`: `ADDefs.Post` gives
`CPost`'s frame (the return address by its word), `SavedOut` and the registry's entries at data bytes outside `sums`'
block; `r_of`: its result, given `F.batch` is the run at a passing nonce (`BatchM`). `nodeBatch`: `NodeHyps.batch`
from `aggregateDeferredClaims`, given `BatchM` and `ADDefs.Pre` from `BatchH.Pre` (`BatchPre`). `BatchShape`: `F.batch`
`none` off `ADDefs.Pre`'s shape, which gives those fields of `BatchPre` (`shape_of`).
-/

namespace X86.Pilot.ADBatchH

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.ADCallees X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees
open X86.Pilot.ADModel X86.Pilot.ADDefs X86.Sym X86.Pilot.MallocKit

@[expose] public section

/-- A word's bytes, data memory at both ends, kept with the word. -/
theorem get_of_word {d d' : DataMem} {a : BitVec 64} (hm : Mapped d a 8) (hm' : Mapped d' a 8)
    (h : word d' a = word d a) {j : Nat} (hj : j < 8) :
    d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j) := by
  have e1 := ByteVecKit.byteOf_word hm hj
  have e2 := ByteVecKit.byteOf_word hm' hj
  rw [h] at e2
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hm j hj)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm' j hj)
  rw [hx, Option.getD_some] at e1
  rw [hy, Option.getD_some] at e2
  rw [hx, hy, ← e1, ← e2]

section
variable [XHost] [AllocModel]

/-- **`ADDefs.Post` is `BatchH`'s `CPost`** with its result `R`. -/
theorem cpost_of {F : Fns} {K Kc : Nat} {m m' : MachineData} (hpre : Pre K Kc m) (hq : Post K m m')
    (hR : BatchH.R F m m') : BatchH.Post F K m m' := by
  obtain ⟨-, hfr, hra, hlv, hcs, hko, hdf⟩ := hq
  obtain ⟨h1, -, h3, hw, -, -, -, -⟩ := ADKit.geo hpre
  have wn := hpre.stk.wNw
  unfold NoWrap at wn
  have hnS : ∀ q, (W K m).toNat ≤ q.toNat → q.toNat < (W K m).toNat + (stack + K + 8) →
      ¬InRange (sBlk m).1 (sBlk m).2 q := by
    intro q a b hin
    have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
    have ap := (ADKit.wsep hpre h0).1
    have hsn := ADKit.wr_nw hpre (sBlk m) (by simp [wrL])
    unfold NoWrap at hsn
    unfold Apart at ap
    rw [inRange_iff hsn] at hin
    omega
  have hM : Mapped m.dmem (rspOf m) 8 := fun i hi => by
    have e := toNat_add_ofNat (rspOf m) i (by omega)
    exact ADGrind.mapped_at hpre.stk.wMap hpre.stk.wNw (by omega) (by omega)
  have hM' : Mapped m'.dmem (rspOf m) 8 := fun i hi => by
    have e := toNat_add_ofNat (rspOf m) i (by omega)
    exact hko _ (hnS _ (by omega) (by omega)) (hM i hi)
  refine ⟨hR, fun q hq => ?_,
    ⟨hcs, fun q hn hm => hko q (fun h => hn ⟨_, List.mem_singleton_self _, h⟩) hm, hdf⟩,
    fun q hm hn => hlv q hm fun h => hn ⟨_, List.mem_singleton_self _, h⟩⟩
  unfold Frame at hq
  by_cases hr : InRange (rspOf m) 8 q
  · have e : q = rspOf m + BitVec.ofNat 64 (q - rspOf m).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    exact get_of_word hM hM' hra hr
  · refine hfr q fun hx => ?_
    rcases hx with ⟨r, hr', hin⟩ | hn
    · simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (.inl ⟨_, by simp [BatchH.wr, a1, outOf], hin⟩)
      · dsimp only at hin
        rw [inRange_iff wn] at hin
        refine hq (.inr (.inr (.inl ?_)))
        rw [inRange_iff (by omega)]
        refine ⟨hin.1, Classical.byContradiction fun hc => hr ?_⟩
        rw [inRange_iff (by omega)]
        omega
      · exact hq (.inl ⟨_, by simp [BatchH.wr], hin⟩)
      · exact hq (.inl ⟨_, by simp [BatchH.wr, BatchH.sv, ADDefs.sv], hin⟩)
      · exact hq (.inl ⟨_, by simp [BatchH.wr, BatchH.sv, ADDefs.sv, sBlk], hin⟩)
      · exact hq (.inr (.inl hin))
    · exact hq (.inr (.inr (.inr hn)))

/-- **`F.batch` is the model's run** at a passing nonce, on the entries `ADDefs.Pre` admits: the two pushes
(`ADX.hOut`) and the claim of the challenges and the value. -/
def BatchM (F : Fns) (K Kc : Nat) : Prop :=
  ∀ m, Pre K Kc m → ∀ n, IsNonce (f1 (inOf m)) lamBits n →
    BatchH.val F m = some (ADX.hOut (nmB m) (nsB m) (run gS (inOf m) n),
      ((run gS (inOf m) n).chs, (run gS (inOf m) n).value))

/-- **`ADDefs.Pre` from the node's precondition** of the call. -/
def BatchPre (F : Fns) (K Kc : Nat) : Prop := ∀ m, BatchH.Pre F K m → Pre K Kc m

/-- **The shape `aggregate_deferred_claims` takes** (`ADDefs.Pre`'s fields of the same names): two claims per public
input, at least one, fewer than `2^32` inputs, `1024` sums per claim, a table of `2^vars` words, `17 ≤ vars ≤ 40`,
every claim's point of `vars` coordinates, a passing nonce below `2^64 - 1`. -/
structure Shape (m : MachineData) : Prop where
  c2 : nc m = 2 * npi m
  s1024 : PushKit.lenAt m.dmem (sv m) = 1024 * nc m
  ncPos : 0 < nc m
  n32 : npi m < 2 ^ 32
  pow2 : nW m = 2 ^ vars m
  v17 : 17 ≤ vars m
  v40 : vars m ≤ 40
  ptLen : ∀ i < nc m, ptN m i = vars m
  nonce : ∃ n, IsNonce (f1 (inOf m)) lamBits n ∧ n + 1 < 2 ^ 64

/-- **`F.batch` is `none` off the shape**: at a call with the image loaded (so the count's cells and the label's hash
are the image's, and the shape a function of `F.batch`'s arguments), a defined model means the shape. -/
def BatchShape (F : Fns) : Prop := ∀ m, X86.Code.ImageLoaded m → (BatchH.val F m).isSome → Shape m

/-- The shape at the node's call, from its precondition. -/
theorem shape_of {F : Fns} {K : Nat} {m : MachineData} (hS : BatchShape F) (hpre : BatchH.Pre F K m) : Shape m :=
  hS m hpre.img hpre.args.2.1

/-- `BatchH`'s result from `ADDefs.Post`'s, `F.batch` the model's run. -/
theorem r_of {F : Fns} {K Kc : Nat} {m m' : MachineData} (hM : BatchM F K Kc) (hpre : Pre K Kc m)
    (hq : Post K m m') : BatchH.R F m m' := by
  obtain ⟨⟨n, hn, hh, hv, hc, hw⟩, -⟩ := hq
  refine ⟨_, _, hM m hpre n hn, hh, hv, hc, ?_⟩
  rw [BitVec.add_assoc]
  exact hw

end

end

end X86.Pilot.ADBatchH

namespace X86.Pilot

open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees

@[expose] public section

/-- **`aggregate_deferred_claims` meets the node's contract** (`NodeAggCallees.BatchH`,
`SweepNodeProgram.NodeHyps.batch`) with `K` bytes of stack, by `aggregateDeferredClaims` with `Kc` for its callees,
given `F.batch` the model's run (`BatchM`) and `ADDefs.Pre` from the node's precondition (`BatchPre`). -/
theorem nodeBatch [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    {F : Fns} {K Kc D : Nat} (hd : DispatchKit.DispatchSpec D) (hsz : 0 < AllocModel.size) (hKc : 328 ≤ Kc)
    (hK480 : 480 ≤ Kc) (hD : D + 200 ≤ Kc) (hP : ADBatchH.BatchPre F K Kc) (hM : ADBatchH.BatchM F K Kc) :
    Spec (Host.addrOf X86.Code.F.Deferred_aggregate_deferred_claims.offset) (BatchH.Pre F K) (BatchH.Post F K) :=
  fun m hm => Eventually.mono (aggregateDeferredClaims h hlibc htop hd hsz hKc hK480 hD m (hP m hm))
    fun _ ⟨h1, h2, hq⟩ => ⟨h1, h2, ADBatchH.cpost_of (hP m hm) hq (ADBatchH.r_of hM (hP m hm) hq)⟩

end

end X86.Pilot
