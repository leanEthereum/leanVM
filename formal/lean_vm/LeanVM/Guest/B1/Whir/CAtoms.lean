/-
  LeanVM.Guest.B1.Whir.CAtoms

  Small blocks of the template at fixed values: a heap buffer, a permutation, a materialized
  pointer, a store.
-/

module

public import LeanVM.Guest.B1.Whir.CBlk
import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Common.Run
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.IntervalCases

/-!
# Small blocks at fixed values

* `heap_blk`: `HeapBuf(g^e)` at `k`: its size `g^e`, its pointer any given word.
* `perm_blk`: a permutation (`osPerm`) at its values: its output run the permutation of the
  words it reads.
* `permS_blk`: the sponge's permutation at its values: its output run the carried sponge's next
  state; `osPad_blk`: the padding run at its first use; `stLoad_blk`: the five loads through a
  pointer naming the sponge, `stIn_blk` the state's cells from a run or a pointer;
  `addr_blk`: the address of an output run held in memory; `osPtr_blk`: the sponge as a pointer.
* `osMatS_blkA`: a fixed buffer's pointer materialized as the plan says.
* `stores_blk`: loads of values already fixed (stores into memory), holding where memory does.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- **A heap buffer** `HeapBuf(g^e)` at `k`, its pointer `p`. -/
theorem heap_blk (σ : Val) (e k : ℕ) (p : E) :
    BlkA M H σ k (k + 2) (osHeap e k) (fun σ' ↦ σ' (.n k) = gw e ∧ σ' (.n (k + 1)) = p) := by
  refine BlkA.ofHM (lstF k [gw e, p]) fun C rd _ σ' _ hr ↦ ?_
  have e0 := lstF_at hr (by simp) 0 (by simp)
  have e1 := lstF_at hr (by simp) 1 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at e0 e1
  refine ⟨?_, e0, e1⟩
  simp only [osHeap, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, osCst]
  exact ⟨e0, trivial⟩

/-- The values `rateIns` reads lie below `out` when the rate's and the four from `z` do. -/
theorem rateIns_below {k : ℕ} {rate : List V} {z out : ℕ} (hr : ∀ v ∈ rate, ∃ j < out, v = .n j)
    (hz : z + 3 < out) : ∀ v ∈ rateIns k rate z, ∃ j < out, v = .n j := by
  unfold rateIns
  split <;>
  · try simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    and_intros <;>
      first
      | exact fun v hv ↦ hr v (List.mem_of_mem_take hv)
      | (refine ⟨_, ?_, rfl⟩; omega)

/-- **A permutation** (`osPerm`), at its values: its output run the cells of the permutation of
the thirteen words it reads, all values below `out`, its value slots at the padding run's zeros. -/
theorem perm_blk {σ : Val} {k : ℕ} {xs : List ℕ} {z cap out : ℕ} (hk : k ≤ 4)
    (hxl : xs.length = 2 * k) (hxs : ∀ j ∈ xs, j < out) (hz : z + 3 < out) (hcap : cap + 5 ≤ out)
    (hz0 : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0)
    (htop : ∀ w ∈ (rateIns k (xs.map V.n) z ++ osRun cap 5).map σ, w.limb 2 = 0) :
    BlkA M H σ out (out + 13) [osPerm k xs z cap out]
      (fun σ' ↦ RunOf σ' (osRun out 13)
        (permOf ((rateIns k (xs.map V.n) z ++ osRun cap 5).map σ))) := by
  set P := permOf ((rateIns k (xs.map V.n) z ++ osRun cap 5).map σ) with hP
  refine BlkA.ofHM (lstF out (cellsList P)) fun C rd _ σ' ha hr ↦ ?_
  have hout : ∀ c (hc : c < 13), σ' (.n (out + c)) = cellsOfState P false ⟨c, hc⟩ := fun c hc ↦ by
    rw [lstF_at hr (by simp [cellsList]) c (by simp [cellsList]; omega)]
    interval_cases c <;> rfl
  have hin : (rateIns k (xs.map V.n) z ++ osRun cap 5).map σ' =
      (rateIns k (xs.map V.n) z ++ osRun cap 5).map σ := by
    refine List.map_congr_left fun v hv ↦ ?_
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := rateIns_below (fun v hv ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
        exact ⟨j, hxs j hj, rfl⟩) hz v hv
      exact ha j hj
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact ha _ (by simp at hj; omega)
  have hz0' : σ' (.n z) = 0 ∧ σ' (.n (z + 1)) = 0 :=
    ⟨by rw [ha _ (by omega)]; exact hz0.1, by rw [ha _ (by omega)]; exact hz0.2⟩
  have hl : (rateIns k (xs.map V.n) z ++ osRun cap 5).length = 13 := by
    rw [List.length_append, length_rateIns hk (by simp [hxl]) z]; simp [osRun]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · simp only [allOk_cons, allOk_nil, and_true, osPerm, permA, stmtOk_atom]
    rw [holds_keccak_permA hl (by simp [osRun]) hz0', hin]
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · have hm : (rateIns k (xs.map V.n) z ++ osRun cap 5).map σ' = (rateIns k (xs.map V.n) z ++ osRun cap 5).map σ :=
        hin
      exact tops_of_map hl hm htop c
    · simp only [osRun, List.getElem_map, List.getElem_range]
      exact hout c.val c.isLt
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [osRun]; omega),
      Option.getD_some]
    simp only [osRun, List.getElem_map, List.getElem_range]
    exact hout c hc

/-- **The sponge's permutation** (`osPerm`) at its values, on the rate cells `xs` of the scalars
`ps` waiting, the padding run's zeros and the five words `capOf S`: its output run the carried
sponge's next state. -/
theorem permS_blk {σ : Val} {k : ℕ} {xs : List ℕ} {z cap out : ℕ} {S : KeccakState}
    {ps : List (E × ℕ)} (hk : ps.length = k) (hk4 : k ≤ 4) (hk3 : k ≠ 3) (hxl : xs.length = 2 * k)
    (hxs : ∀ j ∈ xs, j < out) (hzo : z + 3 < out) (hcap : cap + 5 ≤ out)
    (hx : xs.map (fun j ↦ σ (.n j)) = pendCells ps)
    (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) (hc : (osRun cap 5).map σ = capOf S) :
    BlkA M H σ out (out + 13) [osPerm k xs z cap out]
      (fun σ' ↦ RunOf σ' (osRun out 13) (⟨S, ps⟩ : Fs).perm) := by
  subst hk
  have hr : ((xs.map V.n).take (2 * ps.length)).map σ = pendCells ps := by
    rw [List.take_of_length_le (by simp [hxl]), List.map_map]; exact hx
  have hin : (rateIns ps.length (xs.map V.n) z ++ osRun cap 5).map σ = rateOf ps ++ capOf S := by
    rw [List.map_append, hc, rateIns_words hk4 hk3 hz hz1 hr]
  refine (perm_blk hk4 hxl hxs hzo hcap (padRunOk_zeros hz hz1) (by
    rw [hin]; intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact rateOf_limb2 ps w hw
    · exact capOf_limb2 S w hw)).mono fun σ' h ↦ ?_
  rwa [hin, permOf_carried] at h

/-- **The five loads through a pointer naming `S`** (`stLoadT`) at their values `capOf S`, the
pointer below `b`, on memories where the sponge lies at it. -/
theorem stLoad_blk {σ : Val} {sp b : ℕ} {S : KeccakState} (hspb : sp < b)
    (hsp : ∀ C rd, HM M H C rd → PtrAt rd (σ (.n sp)) S) :
    BlkA M H σ b (b + 5) (stLoadT (.n sp) b) (fun σ' ↦ (osRun b 5).map σ' = capOf S) :=
  blk_lst (capOf S) (by simp [capOf]) fun C rd hC σ' ha hv ↦ by
    have hc : ∀ j < 5, σ' (.n (b + j)) = (capOf S).getD j 0 := fun j hj ↦
      hv j (by simp [capOf]; omega)
    have hp := hsp C rd hC
    have hl : ∀ j < 5, LoadHolds rd (σ' (.n sp)) (8 + j) (σ' (.n (b + j))) := fun j hj ↦ by
      rw [hc j hj, ha _ hspb]; exact hp j hj
    refine ⟨?_, ?_⟩
    · simp only [stLoadT, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load]
      exact ⟨by simpa using hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega),
        hl 4 (by omega)⟩
    · refine List.ext_getElem (by simp [osRun, capOf]) fun j h1 _ ↦ ?_
      simp only [osRun, List.length_map, List.length_range] at h1
      simp only [osRun, List.getElem_map, List.getElem_range]
      rw [hc j h1, List.getD_eq_getElem _ _ (by simp [capOf]; omega)]

/-- **The address of a permutation's output run** (`addrT`) at the word `a`, on memories holding a
run of its state there. -/
theorem addr_blk {σ : Val} {d out : ℕ} {S : KeccakState} {a : E} (hout : out + 13 ≤ d)
    (hrun : ∀ C rd, HM M H C rd → RunOf σ (osRun out 13) S)
    (hS : ∀ C rd, HM M H C rd → StateAt rd a S) :
    BlkA M H σ d (d + 1) [addrT d (osRun out 13)] (fun σ' ↦ σ' (.n d) = a) :=
  blk_lst [a] (by simp) fun C rd hC σ' ha hv ↦ by
    have ea : σ' (.n d) = a := by simpa using hv 0 (by simp)
    refine ⟨?_, ea⟩
    have hst := hS C rd hC
    have hr := hrun C rd hC
    simp only [allOk_cons, allOk_nil, and_true, addrT, stmtOk_atom]
    refine ⟨by rw [ea]; exact hst.1, fun k hk w hw ↦ ?_⟩
    have hk' : k < 13 := by simpa [osRun] using hk
    rw [ea] at hw
    simp only [osRun, List.getElem_map, List.getElem_range]
    rw [ha _ (by omega), runOf_osRun hr k hk']
    exact hst.2 k hk' w ⟨hst.1, hw⟩

/-- **The state's cells `8 .. 12`** (`osStIn`) at their values `capOf S`: copies of the output
run's cells under `run`, else loads through the pointer, the sponge below `b`. -/
theorem stIn_blk {σ : Val} {run : Bool} {sp b : ℕ} {S : KeccakState}
    (hb : sp < b) (hbr : run = true → sp + 13 ≤ b)
    (hS : ∀ C rd, HM M H C rd → SpHeld rd σ run sp S) :
    BlkA M H σ b (b + 5) (osStIn run sp b) (fun σ' ↦ (osRun b 5).map σ' = capOf S) := by
  cases run with
  | false => exact stLoad_blk hb fun C rd hC ↦ by simpa [SpHeld] using hS C rd hC
  | true =>
    have hb13 := hbr rfl
    refine blk_lst (capOf S) (by simp [capOf]) fun C rd hC σ' ha hv ↦ ?_
    have hc : ∀ j < 5, σ' (.n (b + j)) = (capOf S).getD j 0 := fun j hj ↦
      hv j (by simp [capOf]; omega)
    have hr : RunOf σ (osRun sp 13) S := by simpa [SpHeld] using hS C rd hC
    have hcell : ∀ j < 5, σ' (.n (sp + 8 + j)) = (capOf S).getD j 0 := fun j hj ↦ by
      rw [ha _ (by omega), Nat.add_assoc, runOf_osRun hr (8 + j) (by omega)]
      interval_cases j <;> rfl
    refine ⟨?_, ?_⟩
    · simp only [osStIn, ↓reduceIte, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.nil_append, List.cons_append, allOk_cons, allOk_nil, and_true,
        stmtOk_atom, holds_copy, osCp]
      exact ⟨by rw [hc 0 (by omega), hcell 0 (by omega)], by rw [hc 1 (by omega), hcell 1 (by omega)],
        by rw [hc 2 (by omega), hcell 2 (by omega)], by rw [hc 3 (by omega), hcell 3 (by omega)],
        by rw [hc 4 (by omega), hcell 4 (by omega)]⟩
    · refine List.ext_getElem (by simp [osRun, capOf]) fun j h1 _ ↦ ?_
      simp only [osRun, List.length_map, List.length_range] at h1
      simp only [osRun, List.getElem_map, List.getElem_range]
      rw [hc j h1, List.getD_eq_getElem _ _ (by simp [capOf]; omega)]

/-- Under `run`, the sponge's output run holds the state. -/
theorem SpHeld.runOf {rd : Reader} {σ : Val} {run : Bool} {sp : ℕ} {S : KeccakState}
    (h : SpHeld rd σ run sp S) (hr : run = true) : RunOf σ (osRun sp 13) S := by
  simpa [SpHeld, hr] using h

/-- **The sponge as a pointer value** (`osPtr`), at the word `a`: under `run` the address of the
output run, held in memory there, else the pointer already carried. -/
theorem osPtr_blk {σ : Val} {s : OsSt} {S : KeccakState} {a : E} (hb : s.Below)
    (hS : ∀ C rd, HM M H C rd → s.run = true → RunOf σ (osRun s.sp 13) S)
    (hA : ∀ C rd, HM M H C rd → if s.run then RunHeld rd a S else a = σ (.n s.sp)) :
    BlkA M H σ s.k (osPtr s).2.k (osPtr s).1
      (fun σ' ↦ σ' (.n (osPtr s).2.sp) = a ∧ (osPtr s).2.run = false) := by
  unfold osPtr
  cases hr : s.run with
  | true =>
    simp only [↓reduceIte]
    refine (addr_blk (hb.run hr) (fun C rd hC ↦ hS C rd hC hr)
      (fun C rd hC ↦ ?_)).mono fun σ' h ↦ ⟨h, trivial⟩
    have h := hA C rd hC
    simp only [hr, ↓reduceIte] at h
    exact h.stateAt
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine BlkA.of_ne fun ⟨C0, rd0, h0⟩ ↦ BlkA.nil fun σ' ha ↦ ⟨?_, trivial⟩
    have := hA C0 rd0 h0
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at this
    rw [ha _ hb.sp, this]

/-- What `osPtr` keeps: the state's invariants below its next free value, which only grows, its
cursor, claim, padding run and materializations; the sponge after it a pointer. -/
theorem osPtr_facts {s : OsSt} (hb : s.Below) :
    (osPtr s).2.Below ∧ s.k ≤ (osPtr s).2.k ∧ (osPtr s).2.cb = s.cb ∧ (osPtr s).2.co = s.co ∧
      (osPtr s).2.claim = s.claim ∧ (osPtr s).2.pad = s.pad ∧ (osPtr s).2.mats = s.mats ∧
      (osPtr s).2.run = false := by
  have hk : (osPtr s).2.k = if s.run then s.k + 1 else s.k := rfl
  have hs : (osPtr s).2.sp = if s.run then s.k else s.sp := rfl
  have hle : s.k ≤ (osPtr s).2.k := by rw [hk]; split <;> omega
  refine ⟨⟨?_, fun h ↦ by simp [osPtr] at h, ?_, ?_, fun p hp ↦ ?_, fun m hm ↦ ?_⟩, hle, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  · rw [hk, hs]; have := hb.sp; split <;> omega
  · show s.cb < _; have := hb.cb; omega
  · show s.claim < _; have := hb.claim; omega
  · have := hb.pad p hp; omega
  · obtain ⟨a1, a2, a3⟩ := hb.mats m hm; exact ⟨by omega, by omega, by omega⟩

/-- **The padding run at its first use** (`osPad`): set there, or already, holding its constants. -/
theorem osPad_blk {σ : Val} {pad : Option ℕ} {k : ℕ} (hpb : ∀ p, pad = some p → p + 5 ≤ k)
    (hp : ∀ C rd, HM M H C rd → PadOk σ pad) :
    BlkA M H σ k (osPad pad k).2.2 (osPad pad k).1 (fun σ' ↦ PadRunOk σ' (osPad pad k).2.1) := by
  cases pad with
  | some p =>
    show BlkA M H σ k k [] (fun σ' ↦ PadRunOk σ' p)
    refine BlkA.of_ne fun ⟨C0, rd0, h0⟩ ↦ BlkA.nil fun σ' ha ↦ ?_
    have hk := hpb p rfl
    obtain ⟨a0, a1, a2, a3, a4⟩ := hp C0 rd0 h0 p rfl
    exact ⟨by rw [ha _ (by omega)]; exact a0, by rw [ha _ (by omega)]; exact a1,
      by rw [ha _ (by omega)]; exact a2, by rw [ha _ (by omega)]; exact a3,
      by rw [ha _ (by omega)]; exact a4⟩
  | none =>
    show BlkA M H σ k (k + 5) (padRunT k) (fun σ' ↦ PadRunOk σ' k)
    refine blk_lst [keccakPadValue, 0, 0, 0, 0] (by simp) fun C rd _ σ' _ hv ↦ ?_
    have h : PadRunOk σ' k :=
      ⟨by simpa using hv 0 (by simp), by simpa using hv 1 (by simp), by simpa using hv 2 (by simp),
        by simpa using hv 3 (by simp), by simpa using hv 4 (by simp)⟩
    refine ⟨?_, h⟩
    simp only [padRunT, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const]
    exact h

/-- A fixed buffer's pointer, as a block at fixed values. -/
theorem osMatS_blkA {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt} (σ : Val)
    (hbase : base < s.k) (hmb : MatsBelow s.k s.mats) (hm : ∀ C rd, HM M H C rd → MatsOk σ s.mats)
    (hoff : off < u128Bound) :
    BlkA M H σ s.k (osMatS P base off s).2.2.k (osMatS P base off s).1
      (fun σ' ↦ σ' (.n (osMatS P base off s).2.1) = σ (.n base) * gen ^ off ∧
        MatsOk σ' (osMatS P base off s).2.2.mats ∧
        MatsBelow (osMatS P base off s).2.2.k (osMatS P base off s).2.2.mats) :=
  BlkA.ofHM _ (fun C rd hH ↦ osMatS_blk σ hbase hmb (hm C rd hH) hoff) (osMatP_noWin _ _ _ _ _)

/-- The materializations after a fixed buffer's pointer lie below the next free value. -/
theorem osMatS_below {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt} (hmb : MatsBelow s.k s.mats)
    (hbase : base < s.k) : MatsBelow (osMatS P base off s).2.2.k (osMatS P base off s).2.2.mats := by
  by_cases h0 : off = 0
  · simp only [osMatS, osMatsAfter, osMatP, h0, ↓reduceIte]; exact hmb
  · have hk : (osMatS P base off s).2.2.k = s.k + 2 := by
      simp only [osMatS, (osMatP_shape P s.mats base off s.k).2 h0]
    rw [hk]
    exact matsBelow_after hmb hbase (by omega) (by omega)

/-- **Stores**: loads of fixed values, holding where memory holds them. -/
theorem stores_blk {σ : Val} {k : ℕ} {ss : List Stmt}
    (h : ∀ C rd, HM M H C rd → ∀ σ', AgreeBelow k σ σ' → AllOk C rd σ' ss)
    (hw : ss.all Stmt.noWin = true := by kernel_rfl) :
    BlkA M H σ k k ss (fun _ ↦ True) :=
  BlkA.ofHM (fun _ ↦ 0) (fun C rd hH σ' ha _ ↦ ⟨h C rd hH σ' ha, trivial⟩) hw

end
end LeanVM.Guest.B1.Whir
