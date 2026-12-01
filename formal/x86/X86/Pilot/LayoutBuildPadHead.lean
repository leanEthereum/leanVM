module

public import X86.Pilot.LayoutBuildTurnKit
public import X86.Pilot.LayoutBuildPWalks

/-!
# `cpu::layout::build`: a turn's head, to `Table::padding`

`wP` from the tables' loop head (314) to the call of `Table::padding` (`AtPd`): the table `t` (its order byte), its
base and width from the two tables (`TT`), the slice's bounds checks (never failing: `bases[t] + widths[t] <= 158`),
the height `1 << taus[t]`, `skip`, the frame's words.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildPWalks X86.Cfg
open X86.Pilot.KeccakF (tbl)
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

/-- The head's frame words. -/
def LH (m : MachineData) (B : Bufs) (t : Nat) : List (Nat × BitVec 64) :=
  [(144, 6#64), (160, BitVec.ofNat 64 (t + 1)), (544, BitVec.ofNat 64 (t + 1)), (96, BitVec.ofNat 64 (ht m t)),
    (240, BitVec.ofNat 64 (skipS t)), (248, BitVec.ofNat 64 (skipE t)),
    (48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t))]

/-- The tables' numbers. -/
theorem tab_facts : ∀ t < 6, bases.getD t 0 + widths.getD t 0 ≤ 158 ∧ tbase t = bases.getD t 0 ∧
    twid t = widths.getD t 0 ∧ 0 < widths.getD t 0 ∧ (t = 5 → skipS t = 15 ∧ skipE t = 40) ∧
    (t ≠ 5 → skipS t = 0 ∧ skipE t = 0) := by decide

/-- A shift of 1 by a byte: `1 << (b mod 64)`. -/
theorem shl_byte (x : BitVec 64) : ∀ n : Fin 256,
    BinOp.apply .shl .W64 1#64 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 n.val))) =
      BitVec.ofNat 64 (2 ^ (n.val % 64)) := by
  simp only [BinOp.apply, shiftCount, Gf2.low8_replaceLow]
  decide +kernel

/-- A byte, zero-extended after a byte merge. -/
theorem zext_byte (x : BitVec 64) : ∀ n : Fin 256,
    UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 n.val))) =
      BitVec.ofNat 64 n.val := by
  simp only [UnOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  decide +kernel

/-- A single byte as a `wordN`. -/
theorem wordN1_get {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) :
    wordN d a 1 = BitVec.ofNat 64 b.toNat := by
  have h1 := X86.Sym.loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact h
  have hb := b.toNat_lt
  unfold wordN
  rw [h1, show List.range 1 = [0] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Nat.ofBytes, List.foldr_cons, List.foldr_nil,
    Option.getD_some, Nat.zero_mul, Nat.zero_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

/-- The head's values for each table. -/
theorem tab_fin : ∀ t : Fin 6,
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 (bases.getD t.val 0)) (BitVec.ofNat 64 (widths.getD t.val 0)) = false ∧
    (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (bases.getD t.val 0))
      (BitVec.ofNat 64 (widths.getD t.val 0))) (BitVec.ofNat 64 158)) &&
      !(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (bases.getD t.val 0))
        (BitVec.ofNat 64 (widths.getD t.val 0))) (BitVec.ofNat 64 158))) = false ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 (bases.getD t.val 0)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * bases.getD t.val 0) ∧
    byteOf (UnOp.apply .trunc .W8 (BitVec.ofNat 64 t.val)) 0 = UInt8.ofNat t.val ∧
    (if CmpOp.apply .eq .W8 (BitVec.ofNat 64 t.val) (BitVec.ofNat 64 5) = true then 15#64 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 (skipS t.val) ∧
    (if CmpOp.apply .eq .W8 (BitVec.ofNat 64 t.val) (BitVec.ofNat 64 5) = true then 40#64 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 (skipE t.val) := by
  decide +kernel

/-- A mapped word's low byte. -/
theorem wordN1_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    wordN d a 1 = BitVec.ofNat 64 ((word d a).toNat % 256) := by
  have b0 := byteOf_word hm rfl (i := 0) (by decide)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [hx] at b0
  rw [BitVec.add_zero] at hx
  simp only [Option.getD_some, Nat.pow_zero, Nat.div_one] at b0
  rw [wordN1_get hx, b0]
  simp

section
variable [AllocModel] [XHostV]

/-- **At `Table::padding`'s entry**, the call from directive 346. -/
structure AtPd (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label X86.Code.F.Padding_979ccbd7.sym
  ret : retOf st.data = Host.addrOf (k + 347)
  t6 : t < 6
  rsp : rspOf st.data = B0 m
  rdi : reg st.data .rdi = F m + 392#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 t
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  rbp : reg st.data .rbp = BitVec.ofNat 64 (skipS t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (skipE t)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = 0#64
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LH m B t)
  order : (∀ i < 6, st.data.dmem.get? (F m + BitVec.ofNat 64 (152 + i)) = some (UInt8.ofNat i)) ∧
    ∀ i < 4, st.data.dmem.get? (F m + BitVec.ofNat 64 (132 + i)) = some (UInt8.ofNat i)
  tb : st.data.dmem.get? (F m + BitVec.ofNat 64 120) = some (UInt8.ofNat t)
  out : OutAt V m st.data.dmem B.O
  cols : ColsP (DoneB t) V m st.data.dmem B
  bd : Body D V m B st.data

/-- The head's environment: the stack, the two tables, the layout. -/
def EP (m d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B0 m, 760), (tbl bL, 48), (tbl Padding.nL, 48), (layP m, 208)] (fun _ => 0) ret

/-- A byte of a table as at the entry. -/
theorem tabByte {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) (htt : TT D m) {d : DataMem}
    (kp : Keep D m d) {x : BitVec 64 × Nat} (hx : x ∈ ttabs) {j : Nat} (hj : j < x.2) :
    d.get? (x.1 + BitVec.ofNat 64 j) = m.dmem.get? (x.1 + BitVec.ofNat 64 j) := by
  have hnw := htt.nw x hx
  have hw := htt.win x hx
  have hg := htt.reg x hx
  have hm := htt.map x hx
  refine kp.fr _ fun hX => ?_
  rcases hX with hX | hX | hX
  · exact not_inRange_of_apart (hw.mono (Nat.le_refl _) (Nat.le_add_right _ _)) hnw (h.wNw.mono (by omega)) hj hX
  · exact not_inRange_of_apart hg hnw base_nw hj hX
  · have := hm j hj
    rw [hX] at this
    exact absurd this (by decide)

theorem tabWord {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) (htt : TT D m) {d : DataMem}
    (kp : Keep D m d) {x : BitVec 64 × Nat} (hx : x ∈ ttabs) {o : Nat} (ho : o + 8 ≤ x.2) :
    word d (x.1 + BitVec.ofNat 64 o) = word m.dmem (x.1 + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact tabByte h htt kp hx (by omega)

theorem ep_wf {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (htt : TT D m)
    (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EP m d ret).WF := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have lm : Mapped m.dmem (layP m) 208 := h.hMap (layP m, 208) (by simp [hdrs])
  have ln : NoWrap (layP m) 208 := h.hNw (layP m, 208) (by simp [hdrs])
  have lw : Apart (layP m) 208 (W D m) (wN D + 8) := h.hW (layP m, 208) (by simp [hdrs])
  have hb : (tbl bL, 48) ∈ ttabs := by simp [ttabs]
  have hn : (tbl Padding.nL, 48) ∈ ttabs := by simp [ttabs]
  have bw := htt.win _ hb
  have nw := htt.win _ hn
  have bl := htt.hdr _ hb (layP m, 208) (by simp [hdrs])
  have nl := htt.hdr _ hn (layP m, 208) (by simp [hdrs])
  have bn : Apart (tbl bL) 48 (tbl Padding.nL) 48 := (List.pairwise_cons.mp htt.ap).1 (tbl Padding.nL, 48) (by simp)
  have r0 := hN.r0
  have big := hN.big
  have hw := hN.w
  have hb0 := hN.b0
  unfold Apart at lw bw nw
  rw [hw] at lw bw nw
  have a0 : ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ (rspOf m).toNat - wN D ∨
      (rspOf m).toNat - wN D + (wN D + 8) ≤ a.toNat → Apart (B0 m) 760 a n := fun a n ha => by
    unfold Apart
    rw [hb0]
    omega_only [ha, r0, big]
  refine Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨(htt.map _ hb).of_kept hk, htt.nw _ hb⟩,
    ⟨(htt.map _ hn).of_kept hk, htt.nw _ hn⟩, ⟨lm.of_kept hk, ln⟩, trivial⟩ ?_
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
    List.pairwise_singleton _ _⟩⟩⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact a0 _ _ bw
    · exact a0 _ _ nw
    · exact a0 _ _ lw
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact bn
    · exact bl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact nl

end

end

end X86.Pilot.LayoutBuild
