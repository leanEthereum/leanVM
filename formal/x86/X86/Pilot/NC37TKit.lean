module

public import X86.Pilot.NC37Walks2
public import X86.Pilot.NC37S125

/-!
# `induce_basis`' tables task: tools for the query's tail

The frame-only environment (`E0`, `e0`), a `QS` through a walk writing only frame bytes away from the closure's
fields (`qs_frame`), the products' lanes (`prS_lane0`, `prS_lane1`) and the inner loop's flag (`flag_rcx`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

theorem frOk_r0 {lim : List (Nat × Nat × Nat)} (h : frOk lim = true) : lim.all (fun p => p.1 == 0) = true :=
  List.all_eq_true.mpr fun q hq => by
    have := List.all_eq_true.mp h q hq
    simp only [Bool.and_eq_true] at this
    exact this.1.1

section
variable [Labels] (E : Env)

theorem prS_lane0 (a : Nat) : (Sym.vlane (prS a) 0).eval E =
    (BitVec.clmul (E.load 1 a 8) (E.load 2 0 8)).extractLsb' 0 64 := by
  simp only [prS, Sym.eval, VSym.eval, VBin.apply, VUn.apply]
  lane_simp

theorem prS_lane1 (a : Nat) : (Sym.vlane (prS a) 1).eval E =
    (BitVec.clmul (E.load 1 a 8) (E.load 2 0 8)).extractLsb' 64 64 := by
  simp only [prS, Sym.eval, VSym.eval, VBin.apply, VUn.apply]
  lane_simp

/-- The inner loop's first turn never exits. -/
theorem flag_rcx : (SBool.not (SBool.cmp .eq .W8 (Sym.bin .and .W8 (Sym.un .trunc .W32 (Sym.bin .merge .W8 (.reg .rcx)
    (.lit 1))) (.lit 1)) (.lit 0))).eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rcx)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

end

section
variable [XHostV] [AllocModel]

/-- The frame alone. -/
abbrev E0 (m d : MachineData) (r : BitVec 64) : Env := Env.ofMachine d [(B m, 384)] (fun _ => 0) r

theorem e0 {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)} {tb : List (Nat × BitVec 64)}
    {d : MachineData} (hq : QS m i bl tb d) (r : BitVec 64) :
    (E0 m d r).WF ∧ Match (E0 m d r) S167 d ∧
      ∀ o, o + 8 ≤ 384 → (E0 m d r).load 0 o 8 = word d.dmem (B m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hq.bs.cf.kept
  have hwf : (E0 m d r).WF := by env_with [⟨hFm, hFn⟩] [g0, g2, g3]
  have hal0 : ((E0 m d r).base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  refine ⟨hwf, ?_, fun o ho => load_eq (r := 0) rfl hFm ho⟩
  have h0 : Match (E0 m d r) (init [384] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]) d := match_ofMachine
    ⟨rfl, trivial⟩ ⟨hq.r12.trans (eval_ptr rfl 288).symm, hq.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial
    trivial trivial
  exact h0.withAlign hal0

/-- **A `QS` through a walk writing only frame bytes** away from the closure's fields: `Bs`, the blocks and their
words, the part `tb'` of the table the walk misses. -/
theorem qs_frame {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)}
    {tb : List (Nat × BitVec 64)} {d : MachineData} (hq : QS m i bl tb d) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {r : BitVec 64} (hR : R[0]? = some (B m, 384)) {S : SState} {st' : MachineState}
    (hm1 : Match (Env.ofMachine d R vars r) S st'.data) (hwf : (Env.ofMachine d R vars r).WF)
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true) (hl : frOk lim = true)
    (hav : wordsAvoid (ws m) 0 384 lim = true) {tb' : List (Nat × BitVec 64)} (htw : WordsAt d.dmem (B m) tb')
    (htb : wordsAvoid tb' 0 384 lim = true) :
    Bs m i st'.data ∧ FB m i bl st'.data.dmem ∧ WordsAt st'.data.dmem (B m) tb' ∧
      (∀ y ∈ bl, ∀ o, o + 8 ≤ y.2 →
        word st'.data.dmem (y.1 + BitVec.ofNat 64 o) = word d.dmem (y.1 + BitVec.ofNat 64 o)) ∧
      (∀ q, live st'.data.dmem q = live d.dmem q) ∧ Kept d.dmem st'.data.dmem := by
  have hk := hq.bs.cf.kept
  have hie := hq.ie
  have hf1 := hm1.sameOutside_within hwf hww
  have hX := fun (a : BitVec 64) (h : ∃ p ∈ lim, ∃ b sz, (Env.ofMachine d R vars r).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) => wr_frame hpre (d := d) hR hl h
  have hk1 : Kept d.dmem st'.data.dmem := hm1.kept hwf
  have hlv := live_nreg hf1 fun a h => (hX a h).2
  have h0 := frOk_r0 hl
  have hcf1 : CallFrame m (B m) (ws m) st'.data :=
    CallFrame.walk1 hq.bs.cf hm1 hwf hww (r := 0) (sz := 384) hR hav h0
  have hW : ∀ a, (∃ p ∈ lim, ∃ b sz, (Env.ofMachine d R vars r).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) → Wr m d.dmem i a :=
    fun a h => .inr (.inr (.inl (hX a h).1))
  refine ⟨hq.bs.gen hpre (Nat.le_of_lt hie) hcf1 (keptX_of hk1) hf1 hW (fun a _ => hlv a) (fun _ _ _ x _ => hlv x.1),
    hq.fb.gen hpre (Nat.le_of_lt hie) hk hf1 hW (fun x hx => (hq.fb.blk x hx).map.of_kept hk1) (fun x _ => hlv x.1),
    WordsAt.walk htw hm1 hwf hww (r := 0) (sz := 384) hR htb fun q hq' hne => absurd (beq_iff_eq.mp
      (List.all_eq_true.mp h0 q hq')) hne, fun y hy o ho => ?_, hlv, hk1⟩
  refine hq.fb.word hf1 hy (fun a ha hx => ?_) ho
  have := win_some hpre (by omega) (hX a hx).1.1
  rw [blk_none (hq.fb.blk y hy) ha] at this
  exact absurd this (by decide)

end

end

end X86.Pilot.NC37Model
