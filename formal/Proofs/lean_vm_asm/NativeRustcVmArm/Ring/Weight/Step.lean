module

public import NativeRustcVmArm.Ring.Weight.Basic
public import NativeRustcVmArm.Whir.MathFrame

/-! Frame windows and cubic loads and stores for the ring-weight loops. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVm (EWAt WordAt)

set_option linter.concreteInstances false

@[expose] public section

abbrev atF (m0 : MachineData) (o : Nat) : BitVec 64 := fb m0 + BitVec.ofNat 64 o
abbrev atA (a : UInt64) (i : Nat) : BitVec 64 := a.toBitVec + BitVec.ofNat 64 (24 * i)
abbrev total (m : MachineData) : EW := ⟨m.regs.X24, m.regs.X26, m.regs.X23⟩
abbrev Acc (m0 : MachineData) := accW (rL m0) (qL m0) (cL m0)
abbrev limit (m0 : MachineData) := min (nR m0) (nQ m0)

/-- Frame-window equality outside `[lo, hi)`, irrespective of a callee's stack writes. -/
def FrameSame (m0 : MachineData) (d d' : DataMem) (lo hi : Nat) : Prop :=
  ∀ i < 1088, i < lo ∨ hi ≤ i → d'.get? (atF m0 i) = d.get? (atF m0 i)

/-- Frame values used by every nonempty turn. -/
structure Meta (m0 m : MachineData) : Prop where
  x20 : m.regs.X20 = m0.regs.X5
  bytes : WordAt m.dmem (atF m0 32) (UInt64.ofNat (24 * nR m0))
  count : WordAt m.dmem (atF m0 16) (UInt64.ofNat (limit m0))

end

public section

variable {m0 m m' : MachineData}

@[simp] theorem atF_add (o j : Nat) :
    atF m0 o + BitVec.ofNat 64 j = atF m0 (o + j) := NativeRustcVm.addr_add_add _ _ _

theorem slot_next (j : Nat) : slotA m0 j + 24#64 = slotA m0 (j + 1) := by
  change atF m0 (40 + 24*j) + BitVec.ofNat 64 24 = _
  rw [atF_add, show 40 + 24*j + 24 = 40 + 24*(j+1) by omega]

theorem arg_next (a : UInt64) (j : Nat) : atA a j + 24#64 = atA a (j + 1) := by
  change a.toBitVec + BitVec.ofNat 64 (24*j) + BitVec.ofNat 64 24 = _
  rw [NativeRustcVm.addr_add_add, show 24*j + 24 = 24*(j+1) by omega]

theorem size_p {i : Nat} : (Acc m0 i).2.size = nR m0 := by rw [size_accW, size_rL]

theorem prod_end (m0 : MachineData) (k : Nat) :
    prodPart (Acc m0 k).2 (qL m0) ((cL m0).getD k 0) (limit m0) =
      prodOf (Acc m0 k).2 (qL m0) ((cL m0).getD k 0) := by rw [prodOf_eq, size_p, size_qL]

theorem acc_succ {k} (hk : k < 64) :
    Acc m0 (k+1) = wStep (qL m0) (Acc m0 k) ((cL m0).getD k 0) := by
  have hk' : k < (cL m0).size := by rw [size_cL]; exact hk
  unfold Acc
  rw [accW_succ hk', Array.getD, dite_eq_left hk']
  rfl

theorem acc_pow {k j} (hk : k < 64) (hj : j < nR m0) :
    (Acc m0 (k+1)).2.getD j 0 = ((Acc m0 k).2.getD j 0).square := by
  rw [acc_succ hk, wStep_snd]
  simp [Array.getD, size_p, hj]

theorem acc_done : (Acc m0 64).1 = ringWeight (rL m0) (qL m0) (cL m0) := by
  rw [ringWeight_eq, size_cL]

@[simp] theorem eval_add (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]
@[simp] theorem eval_sub (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp only [BinOp.apply, low_W64, ext_W64]
@[simp] theorem eval_xor (a b : BitVec 64) : BinOp.apply .eor .W64 a b = a ^^^ b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem subNat {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem addNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a+b) :=
  (BitVec.ofNat_add a b).symm

theorem beq_nat {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 m) = decide (n = m) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]

theorem at_pc {P : MachineState → Prop} {st : MachineState} {a : Int64} (h : st.pc = a)
    (c : P ⟨st.data, a⟩) : P st := by
  obtain ⟨d, pc⟩ := st
  simp only at h
  subst h
  exact c

theorem match_regs [Kraken.Labels] (m : MachineData) : Match (Env.ofMachine m []) regsS m := match_nil m

theorem match_frame [Kraken.Labels] (h : RingWeightPre m0) (hf : WFr m0 m) :
    Match (Env.ofMachine m [(fb m0, 1088)]) frameS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by decide) (by decide), trivial⟩
    (by rw [hf.sp]; simp [Sym.eval]) trivial trivial trivial trivial

theorem wf_frame (h : RingWeightPre m0) (hf : WFr m0 m) :
    (Env.ofMachine m [(fb m0, 1088)]).WF :=
  win_wf1 ⟨fun i hi ↦ hf.kept _ (frame_mapped h.1 (by decide) i hi), fbw h⟩

theorem wf_three {a b c : BitVec 64} {n p q : Nat}
    (ha : Readable m a n) (hb : Readable m b p) (hc : Readable m c q)
    (hab : Apart a n b p) (hac : Apart a n c q) (hbc : Apart b p c q) :
    (Env.ofMachine m [(a,n),(b,p),(c,q)]).WF :=
  Env.wf_of ⟨ha,hb,hc,trivial⟩ (List.pairwise_cons.mpr ⟨by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hab
    · exact hac, List.pairwise_pair.mpr hbc⟩)

theorem regs_fr [Kraken.Labels] {S : SState} (hf : WFr m0 m)
    (hm : Match (Env.ofMachine m []) S m') (hmem : S.mem = []) (hsp : S.sp = .sp) : WFr m0 m' :=
  hf.ofBlock (match_regs m) hm (Env.wf_nil m) rfl hmem hsp (fun _ h ↦ False.elim (List.not_mem_nil h))

theorem written_in {rs : List (BitVec 64 × Nat)} {S : SState} {r sz : Nat}
    {b : BitVec 64} (hr : rs[r]? = some (b,sz)) (hW : ∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ sz)
    {q : BitVec 64} (hq : Written (Env.ofMachine m rs) S q) :
    b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + sz := by
  obtain ⟨w, hw, b', sz', hb, h1, h2⟩ := hq
  obtain ⟨hwr, hle⟩ := hW w hw
  rw [hwr] at hb
  change rs[r]? = some (b',sz') at hb
  rw [hr] at hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  omega

theorem blockSame [Kraken.Labels] (h : RingWeightPre m0) {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S m') (hwf : (Env.ofMachine m rs).WF)
    {r lo sz : Nat} (hr : rs[r]? = some (atF m0 lo, sz)) (hle : lo + sz ≤ 1088)
    (hW : ∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ sz) : FrameSame m0 m.dmem m'.dmem lo (lo+sz) := by
  intro i hi hne
  apply hm.get?_mem0 hwf
  intro hwr
  obtain ⟨hlo,hhi⟩ := written_in hr hW hwr
  have hl := frame_toNat h (o := lo) (by omega)
  have hb := frame_toNat h (o := i) (by omega)
  rw [hl, hb] at hlo hhi
  omega

theorem blockFr [Kraken.Labels] (h : RingWeightPre m0) (hf : WFr m0 m) {rs : List (BitVec 64 × Nat)}
    {S T : SState} (hm : Match (Env.ofMachine m rs) S m) (hm' : Match (Env.ofMachine m rs) T m')
    (hwf : (Env.ofMachine m rs).WF) (hsp : T.sp = S.sp) {r lo sz : Nat}
    (hr : rs[r]? = some (atF m0 lo,sz)) (hle : lo + sz ≤ 1088)
    (hsl : ∀ p ∈ slots, p.1 + 8 ≤ lo ∨ lo + sz ≤ p.1)
    (hW : ∀ w ∈ T.mem, w.r = r ∧ w.off + w.n ≤ sz) : WFr m0 m' := by
  have hb := frame_toNat h (o := lo) (by omega)
  have hn := hN h
  rw [stack_eq] at hn
  refine hf.step (Match.sp_eq hm hm' hsp) (fun _ h ↦ False.elim (List.not_mem_nil h))
    (hm'.kept hwf) (hm'.sameOutside hwf) (fun q hq ↦ .inl ?_) ?_
  · obtain ⟨h1,h2⟩ := written_in hr hW hq
    rw [hb] at h1 h2
    rw [Sym.inRange_iff (base_noWrap (hN h)), base_toNat (hN h), stack_eq]
    omega
  · intro p hp i hi hq
    obtain ⟨h1,h2⟩ := written_in hr hW hq
    rw [hb] at h1 h2
    have he : (fb m0 + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat =
        m0.regs.SP.toNat - 1088 + (p.1+i) := by
      rw [NativeRustcVm.addr_add_add]
      exact frame_toNat h (by have := slots_le p hp; omega)
    rw [he] at h1 h2
    have := hsl p hp
    omega

theorem FrameSame.bytes {d d' : DataMem} {lo hi o : Nat} {xs : List UInt8}
    (hs : FrameSame m0 d d' lo hi) (hx : NativeRustcVm.BytesAt d (atF m0 o) xs)
    (hF : o + xs.length ≤ 1088) (ho : o + xs.length ≤ lo ∨ hi ≤ o) :
    NativeRustcVm.BytesAt d' (atF m0 o) xs := by
  intro i hi'
  rw [atF_add, hs (o+i) (by omega) (by omega), ← atF_add]
  exact hx i hi'

theorem FrameSame.ew {d d' : DataMem} {lo hi o : Nat} {x : EW}
    (hs : FrameSame m0 d d' lo hi) (hx : EWAt d (atF m0 o) x) (hF : o + 24 ≤ 1088)
    (ho : o + 24 ≤ lo ∨ hi ≤ o) : EWAt d' (atF m0 o) x :=
  hs.bytes hx (by rwa [NativeRustcVm.length_ewBytes]) (by rwa [NativeRustcVm.length_ewBytes])

theorem FrameSame.word {d d' : DataMem} {lo hi o : Nat} {x : UInt64}
    (hs : FrameSame m0 d d' lo hi) (hx : WordAt d (atF m0 o) x) (hF : o + 8 ≤ 1088)
    (ho : o + 8 ≤ lo ∨ hi ≤ o) : WordAt d' (atF m0 o) x :=
  hs.bytes hx (by rwa [NativeRustcVm.length_wordBytes]) (by rwa [NativeRustcVm.length_wordBytes])

theorem Meta.frame (hm : Meta m0 m) (hx20 : m'.regs.X20 = m.regs.X20)
    {lo hi : Nat} (hs : FrameSame m0 m.dmem m'.dmem lo hi) (hlo : 40 ≤ lo) : Meta m0 m' :=
  ⟨hx20.trans hm.x20, hs.word hm.bytes (by decide) (Or.inl (by omega)),
    hs.word hm.count (by decide) (Or.inl (by omega))⟩

theorem apartCall (h : RingWeightPre m0) (hf : WFr m0 m) {o n N : Nat}
    (ho : o + n ≤ 1088) (hN' : 1088 + N ≤ ringWeightStack) :
    OffStack m (atF m0 o) n N := by
  have hN0 : 1088 + N ≤ m0.regs.SP.toNat := Nat.le_trans hN' (hN h)
  unfold OffStack Apart
  rw [stackBelow_eq hf.sp hN0, base_toNat hN0, frame_toNat h (by omega)]
  omega

theorem callSame (h : RingWeightPre m0) (hf : WFr m0 m) {o n N : Nat}
    (ho : o + n ≤ 1088) (hN' : 1088 + N ≤ ringWeightStack)
    (hs : Changes m m' N (atF m0 o) n) : FrameSame m0 m.dmem m'.dmem o (o+n) := by
  intro i hi he
  apply hs
  have hN0 : 1088 + N ≤ m0.regs.SP.toNat := Nat.le_trans hN' (hN h)
  have hb := frame_toNat h (o := o) (by omega)
  have hbi := frame_toNat h (o := i) (by omega)
  have hn : NoWrap (atF m0 o) n := by
    unfold NoWrap; rw [hb]; have := m0.regs.SP.toNat_lt; omega
  have hsN : NoWrap (base m0 (1088 + N)) N := by
    unfold NoWrap; rw [base_toNat hN0]; have := m0.regs.SP.toNat_lt; omega
  intro hwr
  rcases hwr with hwr | hwr
  · rw [Sym.inRange_iff hn, hb, hbi] at hwr
    omega
  · rw [stackBelow_eq hf.sp hN0, Sym.inRange_iff hsN, base_toNat hN0, hbi] at hwr
    omega

theorem ew_write [Kraken.Labels] {env : Env} {S : SState} (hm : Match env S m)
    {r o sz : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b,sz)) (hle : o + 24 ≤ sz)
    {x : EW} {s₀ s₁ s₂ : Sym}
    (w0 : ∀ i < 8, findWrite r (o+i) S.mem = some (s₀,i))
    (w1 : ∀ i < 8, findWrite r (o+8+i) S.mem = some (s₁,i))
    (w2 : ∀ i < 8, findWrite r (o+16+i) S.mem = some (s₂,i))
    (e0 : s₀.eval env = x.c0.toBitVec) (e1 : s₁.eval env = x.c1.toBitVec)
    (e2 : s₂.eval env = x.c2.toBitVec) : EWAt m.dmem (b + BitVec.ofNat 64 o) x := by
  have h0 := hm.bytesAt_write hb (by omega) w0
  have h1 := hm.bytesAt_write hb (o := o+8) (by omega) w1
  have h2 := hm.bytesAt_write hb (o := o+16) (by omega) w2
  rw [wordBytes_reg, e0, UInt64.ofBitVec_toBitVec] at h0
  rw [wordBytes_reg, e1, UInt64.ofBitVec_toBitVec] at h1
  rw [wordBytes_reg, e2, UInt64.ofBitVec_toBitVec] at h2
  refine NativeRustcVm.ewAt_iff.mpr ⟨h0, ?_, ?_⟩
  · rw [NativeRustcVm.addr_add_add]; exact h1
  · rw [NativeRustcVm.addr_add_add]; exact h2

theorem ew_copy [Kraken.Labels] {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S m') {r o sz s p sz' : Nat} {b a : BitVec 64}
    (hb : rs[r]? = some (b,sz)) (ha : rs[s]? = some (a,sz')) (hle : o+24 ≤ sz)
    (w0 : ∀ i < 8, findWrite r (o+i) S.mem = some (.load s p 8,i))
    (w1 : ∀ i < 8, findWrite r (o+8+i) S.mem = some (.load s (p+8) 8,i))
    (w2 : ∀ i < 8, findWrite r (o+16+i) S.mem = some (.load s (p+16) 8,i))
    {x : EW} (hx : NativeRustcVm.ewOf m.dmem (a + BitVec.ofNat 64 p) = x) :
    EWAt m'.dmem (b + BitVec.ofNat 64 o) x := by
  apply ew_write hm hb hle w0 w1 w2
  · rw [load_c0 ha, hx]
  · rw [load_c1 ha, hx]
  · rw [load_c2 ha, hx]

theorem hb [Host] {k : Nat} {ds : List Directive} {j : Nat} (h : ds.IsInfixAt code j)
    (hne : ds ≠ []) (hp : Placed code k) : ds.IsInfixAt Host.prog (k + j) := h.trans hp.1 hne

end

end NativeRustcVmArm.Ring.Weight
