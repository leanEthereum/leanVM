module

public import X86.Pilot.NewCall0SKit2
public import X86.Pilot.NewCall0SBytes

/-!
# `__aggregate_with`'s witness task (`New_call`): `Enc`'s hasher cuts kept

`Lo`: what a walk writing its return slot and a callee writing under the frame or from `SP m + 1216` change. Through
such a change the frame's words and bytes below 1216 stay (`bytes_lo`, `ws_lo`), so `LF`, `KF`, `EK` stay, and an
`XE` cut steps to the next with its hashers' values (`xe_next`). `ematch`: the walks' environment between `Enc`'s
calls. `tuple_lo`: the tuple through a change of the stack window. `encI_take`: `Enc`'s input's prefixes.
-/

namespace X86.Pilot.NewCall0SKit3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit
  X86.Pilot.NewCall0SKit2 X86.Pilot.HasherModel X86.Pilot.NewCall0SBytes

@[expose] public section

/-- Bytes a change may write keeping the frame below `SP m + 1216`. -/
def Lo (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 1232 ≤ q.toNat

theorem adrs_length (a b c d e f : Nat) : (adrs a b c d e f).length = 32 := by
  simp [adrs, be64, be32]

theorem be32_length (x : Nat) : (be32 x).length = 4 := rfl

section
variable [XHostV]

/-- `Enc`'s input's prefixes. -/
theorem encI_take {m : MachineData} {i l : Nat} (hl : (sgOf m i l).length = 16) :
    (encI m i l).take 16 = seedB m.dmem (sT m i) ∧
    (encI m i l).take 48 = seedB m.dmem (sT m i) ++ adrs l (trS m i l) 7 (lfS m i l) 0 0 ∧
    (encI m i l).take 64 = seedB m.dmem (sT m i) ++ adrs l (trS m i l) 7 (lfS m i l) 0 0 ++ sgOf m i l ∧
    (encI m i l).take 68 = encI m i l := by
  have hs : (seedB m.dmem (sT m i)).length = 16 := bytesOf_length _ _ _
  have ha := adrs_length l (trS m i l) 7 (lfS m i l) 0 0
  have hb := be32_length (ctS m i l)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [encI, List.take_append, hs, ha, hl, hb, List.take_of_length_le]

end

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
theorem bytes_lo (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → Lo m q) {o n : Nat} (h : o + n ≤ 1216) :
    bytesOf d' (SP m + BitVec.ofNat 64 o) n = bytesOf d (SP m + BitVec.ofNat 64 o) n :=
  List.map_congr_left fun j hj => by
    have hj' := List.mem_range.mp hj
    rw [hf _ fun hy => by
      have := hY _ hy
      unfold Lo at this
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at this
      omega]

omit [XHostV] in
theorem ws_lo (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → Lo m q) {tbl : List (Nat × BitVec 64)} (h : WordsAt d (SP m) tbl)
    (hb : tbl.all (fun p => decide (p.1 + 8 ≤ 1216)) = true) : WordsAt d' (SP m) tbl :=
  ws_stack hpre h hf (fun p hp => by have := of_decide_eq_true (List.all_eq_true.mp hb p hp); omega)
    fun q hq p hp => by
      have := of_decide_eq_true (List.all_eq_true.mp hb p hp)
      have := hY q hq
      unfold Lo at this
      omega

theorem lf_lo (hpre : Pre m) {l : Nat} {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → Lo m q) (h : LF m i l d) : LF m i l d' :=
  ⟨h.lt, h.ok, ws_lo hpre hf hY h.ws (by simp), by rw [bytes_lo hpre hf hY (by decide)]; exact h.sg⟩

omit [XHostV] in
theorem kf_lo (hpre : Pre m) {l : Nat} {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → Lo m q) (h : KF m i l d) : KF m i l d' :=
  ⟨by rw [bytes_lo hpre hf hY (by decide)]; exact h.tr, by rw [bytes_lo hpre hf hY (by decide)]; exact h.ly,
    by rw [bytes_lo hpre hf hY (by decide)]; exact h.lf, ws_lo hpre hf hY h.ws (by simp)⟩

theorem ek_lo (hpre : Pre m) {l : Nat} {d d' : MachineData} {Y : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem Y) (hY : ∀ q, Y q → Lo m q) (h : EK m i l d)
    (r14 : d'.regs.get64 .r14 = d.regs.get64 .r14) (r15 : d'.regs.get64 .r15 = d.regs.get64 .r15)
    (rbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (r12 : d'.regs.get64 .r12 = d.regs.get64 .r12)
    (rbx : d'.regs.get64 .rbx = d.regs.get64 .rbx) : EK m i l d' :=
  ⟨lf_lo hpre hf hY h.lf, kf_lo hpre hf hY h.kf, r14.trans h.r14, r15.trans h.r15, rbp.trans h.rbp,
    r12.trans h.r12, rbx.trans h.rbx⟩

/-- **The next cut of `Enc`'s hasher** (to 851), through a change keeping the frame below 1216 and the registers. -/
theorem xe_next (hpre : Pre m) {k l p n1 n2 p' n1' n2' : Nat} {st st2 : MachineState}
    (hX : XE k m i d0 l p n1 n2 st) (hpc : st2.pc = Host.addrOf (k + p')) (hsh : SH m i d0 (hsOf m i l) st2)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st2.data.dmem Y) (hY : ∀ q, Y q → Lo m q)
    (r14 : st2.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (r15 : st2.data.regs.get64 .r15 = st.data.regs.get64 .r15)
    (rbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (r12 : st2.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (rbx : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (r13 : st2.data.regs.get64 .r13 = st.data.regs.get64 .r13) (hp : p ≤ 851) (hp' : p' ≤ 851)
    (h1 : HVs st2.data.dmem (SP m + BitVec.ofNat 64 1216) ((encI m i l).take n1'))
    (h2 : 843 ≤ p' → HVs st2.data.dmem (SP m + BitVec.ofNat 64 2240) ((encI m i l).take n2')) :
    XE k m i d0 l p' n1' n2' st2 :=
  ⟨hpc, hsh, ek_lo hpre hf hY hX.ek r14 r15 rbp r12 rbx, by rw [bytes_lo hpre hf hY (by decide)]; exact hX.ad,
    fun _ => by rw [bytes_lo hpre hf hY (by decide)]; exact hX.ad4 (by omega),
    fun _ => r13.trans (hX.ct hp), fun h => absurd h (by omega), h1, h2⟩

/-- The walks' environment and match between `Enc`'s calls: region 0 the frame, R12 1216, R14 208, RBX 2240. -/
theorem ematch (hpre : Pre m) {l : Nat} {hs : List Strm} {st : MachineState} (hsh : SH m i d0 hs st)
    (hek : EK m i l st.data) (ret : BitVec 64) :
    let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret
    E.WF ∧ Match E ((init [3392] [(.r12, .ptr 0 1232), (.r14, .ptr 0 224), (.rbx, .ptr 0 2256),
      (.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  refine ⟨env0 hpre hsh.sb.cf.kept _, ?_⟩
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      (init [3392] [(.r12, .ptr 0 1232), (.r14, .ptr 0 224), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(hek.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
      (hek.r14.trans (sp_r m 208)).trans (eval_ptr rfl 224).symm,
      (hek.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm, hsh.sb.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- **The tuple's bytes through a change of the stack window**, as at the entry. -/
theorem tuple_lo (hpre : Pre m) (hP : PS m) {st : MachineState} (h : SB m i d0 st) {d' : DataMem}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' Y)
    (hY : ∀ q, Y q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) {o n : Nat} (hn : o + n ≤ 7804) :
    bytesOf d' (tO m i o) n = bytesOf m.dmem (tO m i o) n := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨tM, tN, tZ', tB, tO'⟩ := hP.tM i h.rng.1 h.rng.2
  unfold Apart at tZ'
  rw [tO]
  refine (List.map_congr_left fun j hj => ?_).trans (tuple_bytes hpre hP h hn)
  have hj' := List.mem_range.mp hj
  rw [hf _ fun hy => by
    have := hY _ hy
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at this
    omega]

omit [XHostV] in
/-- A frame walk's writes are in the stack window. -/
theorem wy_stk (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hl : inF lim = true) {q : BitVec 64} (h : WY m lim q) :
    (Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨p, hp, h1, h2⟩ := h
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

end

end X86.Pilot.NewCall0SKit3
