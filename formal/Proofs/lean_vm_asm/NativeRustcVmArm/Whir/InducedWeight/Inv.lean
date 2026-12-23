module

public import NativeRustcVmArm.Whir.InducedWeight.Exec
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVm.Whir.MathInduced
public import NativeRustcVm.Whir.MathSubspace

/-! The induced-weight loops track the sum in three registers and the next power in memory.
All intermediate buffers live in the frame; until the epilogue this is the only memory changed. -/

namespace NativeRustcVmArm.Whir.InducedWeight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (Region WordAt WordsAt BytesAt EWAt ewOf ewsOf length_wordBytes length_ewBytes)
open NativeRustcVm.Transcript (off)

@[expose] public section

abbrev fb (m : MachineData) := m.regs.SP.toBitVec - BitVec.ofNat 64 1296
abbrev a (m : MachineData) (o : Nat) := off (fb m) o
abbrev Fr (m : MachineData) := Frame m 1296 inducedWeightStack slots []
abbrev W (m st : MachineData) (o : Nat) (v : UInt64) := WordAt st.dmem (a m o) v
abbrev C (m st : MachineData) (o : Nat) (v : EW) := EWAt st.dmem (a m o) v

def table (m : MachineData) := subspaceTable m.regs.X1.toNat
def queries (m : MachineData) := wordSlice m m.regs.X2.toBitVec m.regs.X3.toNat
def lambda (m : MachineData) := ewOf m.dmem m.regs.X4.toBitVec
def point (m : MachineData) := slice m m.regs.X5 m.regs.X6
def count (m : MachineData) := m.regs.X3.toNat
def qa (m : MachineData) (j : Nat) := off m.regs.X2.toBitVec (8 * j)
def pa (m : MachineData) (i : Nat) := off m.regs.X5.toBitVec (24 * i)
def wa (m : MachineData) (i : Nat) := a m (584 + 8 * i)
def what (m : MachineData) (j : Nat) := subspaceAt m.regs.X1.toNat ((queries m).getD j 0)
def len (m : MachineData) (j : Nat) := min (point m).size (what m j).size
def tot (m : MachineData) (j : Nat) := indTot m.regs.X1.toNat (queries m) (lambda m) (point m) j
def prod (m : MachineData) (j i : Nat) := indProd (point m) (what m j) (tot m j).2 i

def sumReg (st : MachineData) : EW := ⟨st.regs.X21, st.regs.X19, st.regs.X29⟩

structure Fixed (m st : MachineData) : Prop where
  out : W m st 8 m.regs.X0
  wp : W m st 16 (UInt64.ofBitVec (a m 584))
  pp : W m st 24 m.regs.X5
  tn : W m st 32 (table m).size.toUInt64
  tp : W m st 40 (UInt64.ofBitVec (a m 80))
  qe : W m st 48 (UInt64.ofBitVec (qa m (count m)))
  lp : W m st 56 m.regs.X4
  pn : W m st 64 m.regs.X6
  size : (table m).size ≤ 31
  items : PairsAt st.dmem (a m 80) (table m).toList

structure Outer (m st : MachineData) (j : Nat) : Prop where
  fr : Fr m st
  fx : Fixed m st
  hj : j < count m
  qp : st.regs.X23.toBitVec = qa m j
  sum : sumReg st = (tot m j).1
  power : C m st 1088 (tot m j).2

structure Running (m st : MachineData) (j : Nat) : Prop where
  fr : Fr m st
  fx : Fixed m st
  hj : j < count m
  qp : st.regs.X23.toBitVec = qa m (j + 1)
  sum : sumReg st = (tot m j).1
  power : C m st 1088 (tot m j).2
  values : NativeRustcVm.BufWordsAt st.dmem (a m 576) rootCap (what m j).toList

structure Inner (m st : MachineData) (j i : Nat) : Prop where
  run : Running m st j
  hi : i < len m j
  pt : st.regs.X24.toBitVec = pa m i
  wt : st.regs.X25.toBitVec = wa m i
  left : st.regs.X22.toNat = len m j - i
  product : C m st 1112 (prod m j i)

structure Acc (m st : MachineData) (j : Nat) : Prop where
  run : Running m st j
  product : C m st 1112 (prod m j (len m j))

structure Done (m st : MachineData) : Prop where
  fr : Fr m st
  out : W m st 8 m.regs.X0
  sum : sumReg st = (tot m (count m)).1

/-- The frame bytes in this half-open interval were left unchanged. -/
def Keep (m st st' : MachineData) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → st'.dmem.get? (a m i) = st.dmem.get? (a m i)

end

public section

variable {m st st' : MachineData}

@[simp] theorem queries_size (m : MachineData) : (queries m).size = count m := by simp [queries, count, wordSlice]
@[simp] theorem point_size (m : MachineData) : (point m).size = m.regs.X6.toNat := by simp [point, slice]
@[simp] theorem what_size (m : MachineData) (j : Nat) : (what m j).size = (table m).size := subspaceAtTable_size _ _

theorem stk : 1296 ≤ inducedWeightStack ∧ 1296 + subspaceTableStack ≤ inducedWeightStack ∧
    1296 + subspaceAtTableStack ≤ inducedWeightStack ∧ 1296 + ewMulStack ≤ inducedWeightStack ∧
    1296 + kmulStack ≤ inducedWeightStack := by native_decide

theorem slots_hi : ∀ q ∈ slots, q.1 + 8 ≤ 1296 := by native_decide
theorem slots_lo : ∀ q ∈ slots, 1200 ≤ q.1 := by native_decide

theorem Keep.bytes {lo hi o : Nat} {bs : List UInt8} (h : Keep m st st' lo hi)
    (ho : lo ≤ o) (hh : o + bs.length ≤ hi) (hv : NativeRustcVm.BytesAt st.dmem (a m o) bs) :
    NativeRustcVm.BytesAt st'.dmem (a m o) bs := by
  intro i hi
  change st'.dmem.get? (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = _
  rw [addr_add, show fb m + BitVec.ofNat 64 (o + i) = a m (o + i) from rfl,
    h _ (by omega) (by omega)]
  change st.dmem.get? (fb m + BitVec.ofNat 64 (o + i)) = _
  rw [← addr_add]
  exact hv i hi

theorem Keep.word {lo hi o : Nat} {w : UInt64} (h : Keep m st st' lo hi)
    (ho : lo ≤ o) (hh : o + 8 ≤ hi) (hv : W m st o w) : W m st' o w :=
  h.bytes ho (by simpa only [length_wordBytes] using hh) hv

theorem Keep.ew {lo hi o : Nat} {v : EW} (h : Keep m st st' lo hi)
    (ho : lo ≤ o) (hh : o + 24 ≤ hi) (hv : C m st o v) : C m st' o v :=
  h.bytes ho (by simpa only [length_ewBytes] using hh) hv

theorem Keep.pairs {lo hi o : Nat} {ps : List (UInt64 × UInt64)} (h : Keep m st st' lo hi)
    (ho : lo ≤ o) (hh : o + 16 * ps.length ≤ hi) (hv : PairsAt st.dmem (a m o) ps) :
    PairsAt st'.dmem (a m o) ps := by
  refine h.bytes ho ?_ hv
  rw [NativeRustcVm.length_wordsBytes]
  simp [pairWords]
  omega

theorem Keep.what {lo hi : Nat} {xs : List UInt64} (h : Keep m st st' lo hi)
    (ho : lo ≤ 576) (hh : 832 ≤ hi) (hv : NativeRustcVm.BufWordsAt st.dmem (a m 576) rootCap xs) :
    NativeRustcVm.BufWordsAt st'.dmem (a m 576) rootCap xs := by
  obtain ⟨hxs, hlen, hvals⟩ := hv
  have hx : xs.length ≤ 31 := hxs
  refine ⟨hxs, h.word ho (by omega) hlen, ?_⟩
  have he : a m 576 + 8#64 = a m 584 := by unfold a off; rw [addr_add]
  rw [he] at hvals ⊢
  apply h.bytes (by omega) _ hvals
  rw [NativeRustcVm.length_wordsBytes]; omega

theorem Fixed.keep (h : Fixed m st) (hk : Keep m st st' 8 576) : Fixed m st' :=
  ⟨hk.word (by native_decide) (by native_decide) h.out, hk.word (by native_decide) (by native_decide) h.wp,
    hk.word (by native_decide) (by native_decide) h.pp, hk.word (by native_decide) (by native_decide) h.tn,
    hk.word (by native_decide) (by native_decide) h.tp, hk.word (by native_decide) (by native_decide) h.qe,
    hk.word (by native_decide) (by native_decide) h.lp, hk.word (by native_decide) (by native_decide) h.pn, h.size,
    hk.pairs (by native_decide) (by change 80 + 16 * (table m).size ≤ 576; have := h.size; omega) h.items⟩

theorem frameIn (hS : StackOk m inducedWeightStack) (hf : Fr m st)
    {o n N : Nat} (hle : o + n ≤ 1296) (hN : 1296 + N ≤ inducedWeightStack) :
    WhirIn st (a m o) n N := by
  obtain ⟨hm, hn, he⟩ := frame_ok hS stk.1
  refine ⟨hf.readable (Readable.sub ⟨hm, hn⟩ hle), ?_⟩
  have hs := hS.2.1
  have hsp : m.regs.SP.toNat = m.regs.SP.toBitVec.toNat := rfl
  have hlt := m.regs.SP.toBitVec.isLt
  unfold OffStack Apart stackBelow a off
  rw [hf.sp]
  right
  rw [toNat_sub_ofNat (by rw [he]; omega), toNat_add_ofNat' (by rw [he]; omega), he]
  omega

theorem extIn (hS : StackOk m inducedWeightStack) (hf : Fr m st)
    {N : Nat} (hN : 1296 + N ≤ inducedWeightStack) {p : BitVec 64} {n : Nat}
    (hr : WhirIn m p n inducedWeightStack) : WhirIn st p n N :=
  ⟨hf.readable hr.1, hf.offStack hS hN hr.2⟩

theorem frame_env [Labels] (hS : StackOk m inducedWeightStack) (hf : Fr m st) :
    (Env.ofMachine st [(fb m, 1296)]).WF ∧
      Match (Env.ofMachine st [(fb m, 1296)]) frS st := by
  obtain ⟨hm, hn, -⟩ := frame_ok hS stk.1
  refine ⟨wf_one (fun i hi ↦ hf.kept _ (hm i hi)) hn, ?_⟩
  exact match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS stk.1 rfl, trivial⟩
    (by rw [hf.sp]; simp [Sym.eval]) trivial trivial trivial trivial

theorem changes_out {a' : BitVec 64} {n N : Nat} (h : Changes st st' N a' n) :
    ChangesIn st st' N [⟨a', n⟩] :=
  fun p hp ↦ h p fun he ↦ hp (he.elim (fun h' ↦ .inl ⟨⟨a', n⟩, List.mem_singleton_self _, h'⟩) .inr)

theorem call_out (hS : StackOk m inducedWeightStack) (hf : Fr m st) {N o n : Nat}
    (hN : 1296 + N ≤ inducedWeightStack) (ho : o + n ≤ 1200)
    (hc : ChangesIn st st' N [⟨a m o, n⟩]) (hs : Saved st st') : Fr m st' :=
  hf.call_out hS hN (Nat.le_trans ho (by native_decide))
    (fun q hq ↦ ⟨ho.trans (slots_lo q hq), slots_hi q hq⟩) hc hs

theorem call_keep (hS : StackOk m inducedWeightStack) (hf : Fr m st) {N o n lo hi : Nat}
    (hN : 1296 + N ≤ inducedWeightStack) (hon : o + n ≤ 1296) (hiF : hi ≤ 1296)
    (hA : hi ≤ o ∨ o + n ≤ lo) (hc : ChangesIn st st' N [⟨a m o, n⟩]) : Keep m st st' lo hi := by
  intro i hil hih
  refine hc _ fun hp ↦ ?_
  obtain ⟨-, hn, -⟩ := frame_ok hS stk.1
  have hfb : (fb m).toNat + 1296 ≤ 2 ^ 64 := hn
  rcases hp with ⟨r, hr, hp⟩ | hp
  · obtain rfl := List.mem_singleton.mp hr
    change InRange (a m o) n (a m i) at hp
    by_cases hz : n = 0
    · subst n; unfold InRange at hp; omega
    have hwn := NativeRustcVm.NoWrap.sub (show NativeRustcVm.NoWrap (fb m) 1296 from hfb) hon
    rw [Sym.inRange_iff hwn] at hp
    change (fb m + BitVec.ofNat 64 o).toNat ≤ (fb m + BitVec.ofNat 64 i).toNat ∧
      (fb m + BitVec.ofNat 64 i).toNat < (fb m + BitVec.ofNat 64 o).toNat + n at hp
    rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)] at hp
    omega
  · have hs := hS.2.1
    have hlt := m.regs.SP.toNat_lt
    unfold stackBelow at hp
    rw [hf.sp] at hp
    exact not_inRange_below (by omega) hp

theorem block_fr [Labels] {env : Env} {S₀ S₁ : SState} (hS : StackOk m inducedWeightStack)
    (hf : Fr m st) (hm₀ : Match env S₀ st) (hm₁ : Match env S₁ st') (hwf : env.WF)
    (hd : st.dmem = env.mem0) (hk : keepsRegs S₀ S₁ (freeRegs slots) = true)
    {o n w : Nat} (hr : env.regions[0]? = some (a m o, n)) (hw : w ≤ n) (ho : o + w ≤ 1200)
    (hmem : ∀ v ∈ S₁.mem, v.r = 0 ∧ v.off + v.n ≤ w) : Fr m st' :=
  hf.of_block hm₀ hm₁ hwf hd hk hr hw hmem
    (fun _ h ↦ .inr (inRange_frame_sub hS stk.1 (ho.trans (by native_decide)) h))
    (fun q hq i hi ↦ not_inRange_slot hS stk.1 (ho.trans (by native_decide))
      (slots_hi q hq) hi (.inl (ho.trans (slots_lo q hq))))

theorem block_keep [Labels] {env : Env} {S₁ : SState} (hwf : env.WF) (hm : Match env S₁ st')
    (hd : st.dmem = env.mem0) (hS : StackOk m inducedWeightStack)
    {o n lo hi : Nat} (hr : env.regions[0]? = some (a m o, n)) (ho : o < 1296) (hhi : hi ≤ 1296)
    (hmem : ∀ w ∈ S₁.mem, w.r = 0 ∧ (hi ≤ o + w.off ∨ o + w.off + w.n ≤ lo)) : Keep m st st' lo hi := by
  intro i hil hih
  rw [hd]
  refine hm.get?_mem0 hwf ?_
  rintro ⟨w, hw, b, sz, hb, hlo, hhi'⟩
  obtain ⟨he, h⟩ := hmem w hw
  rw [he, hr] at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  have hfb : (fb m).toNat + 1296 ≤ 2 ^ 64 := (frame_ok hS stk.1).2.1
  unfold a off at hlo hhi'
  rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)] at hlo hhi'
  omega

theorem dmem_keep (hd : st'.dmem = st.dmem) {lo hi : Nat} : Keep m st st' lo hi := by
  intro i _ _; rw [hd]

theorem loadW {env : Env} {o : Nat} {v : UInt64} (hd : env.mem0 = st.dmem)
    (hb : env.base 0 = fb m) (h : W m st o v) : env.load 0 o 8 = v.toBitVec :=
  load_word (by rw [hd, hb]; exact h)

theorem loadC {env : Env} {o : Nat} {v : EW} (hd : env.mem0 = st.dmem)
    (hb : env.base 0 = fb m) (h : C m st o v) :
    env.load 0 o 8 = v.c0.toBitVec ∧ env.load 0 (o + 8) 8 = v.c1.toBitVec ∧
      env.load 0 (o + 16) 8 = v.c2.toBitVec := KeccakGkr.load_ew (by rw [hd, hb]; exact h)

end
end NativeRustcVmArm.Whir.InducedWeight
