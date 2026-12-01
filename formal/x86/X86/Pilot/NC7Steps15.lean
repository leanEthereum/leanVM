module

public import X86.Pilot.NC7Steps13
public import X86.Pilot.NC7Steps14

/-!
# `New_call_7`: the rows inputs' transposes and loops

211 (`R211`): `transpose64` on the rows, to 216 (`R216`); the column's store (`col_storeG`), then the next block (190),
lane (183) or the inputs' end (238). The rows loops (`rturns`, `rblock`, `rblocks`, `rlanes`) and both inputs' paths
from 80 to 238 (`inputs`).
-/

namespace X86.Pilot.NC7Steps15

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps10
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps12 X86.Pilot.NC7Steps13 X86.Pilot.NC7Steps14 X86.Pilot.NC7Facts2
  X86.Pilot.NC7Facts4

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The column's store**, from a point with the task's facts and the transposed rows. -/
theorem col_storeG {m : MachineData} (hP : Pre m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (hl : l < 25)
    (hw : w < 8) {st : MachineState} (htf : TF m g sP uP (wsB m g sP uP) st.data)
    (hst0 : Loaded m g sP l w st.data.dmem)
    (hrows : ∀ i < 64, word st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) =
      NC7Model.load (inpOf m) g (512 * l + 8 * i + w)) {S : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)]
      (fun _ => 0) 0) S st1.data)
    (hwf : (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)]
      (fun _ => 0) 0).WF)
    (ww : writesWithin S col64 = true) (rg : S.regions = [41720, 4040])
    (hcol : (List.range 64).all (fun i => loadSym S.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) = true)
    (hsp : rspOf st1.data = G m + BitVec.ofNat 64 8) :
    TF m g sP uP (wsB m g sP uP) st1.data ∧ Loaded m g sP l (w + 1) st1.data.dmem ∧
      ∀ o, o + 8 ≤ 41720 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  have hsB := htf.sB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  obtain ⟨hmG, -⟩ := mapG hP htf.cf.kept
  have hc : (sP + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat = sP.toNat + (4096 * l + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  have hf : SameOutside st.data.dmem st1.data.dmem
      (fun q => ∃ i < 64, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) 8 q) := by
    refine (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    unfold col64 at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    dsimp only at hb h1 h2
    simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨i, hi', ?_⟩
    rw [hc] at h1 h2
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hS : ∀ q, (∃ i < 64, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) 8 q) →
      InRange sP 102400 q := fun q ⟨i, hi, h⟩ => h.widen (by omega) hsB.nw (by decide)
  have hk : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfw : ∀ o, o + 8 ≤ 41720 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj h => frame_notS hP hsB (o := o + j) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact hS _ h)
  have hcf : CallFrame m (G m) (wsB m g sP uP) st1.data :=
    htf.cf.keep hf (fun p hp j hj h => frame_notS hP hsB (o := p.1 + j)
      (by have := inFrame_of (ws := wsB m g sP uP) (by simp [wsB, wsG, wsE, wsX]) p hp; omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact hS _ h)) hm1.df hk
  refine ⟨TF.step hP htf hcf hsp hf (fun q h => .inr (hS q h)) hk fun h => frame_notS hP hsB (by decide) (hS _ h),
    Loaded.col hl hw hsB.nw hst0 hf (fun q h => h) fun i hi => ?_, hfw⟩
  have h1 := hm1.word hwf (r := 1) (sz := 4040) (o := 64 * i) (by rw [rg]; rfl) rfl (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [h1]
  have hci := List.all_eq_true.mp hcol i (List.mem_range.mpr hi)
  simp only [beq_iff_eq, Nat.zero_add] at hci
  rw [hci]
  show (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0) 0).load
    0 (184 + 8 * i) 8 = _
  rw [load_eq (r := 0) rfl hmG (by omega)]
  exact hrows i hi


/-- **Rows, the rows transposed** (216): row `i` is the state's word of lane `l`, position `i`, block `w`. -/
structure R216 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 216)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  l25 : l < 25
  w8 : w < 8
  rl : RL m g sP l st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 w
  r13 : reg st.data .r13 = BitVec.ofNat 64 (512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l + 12800 * w)
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rbp : reg st.data .rbp = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l)
  rows : ∀ i < 64, word st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) =
    NC7Model.load (inpOf m) g (512 * l + 8 * i + w)
  st0 : Loaded m g sP l w st.data.dmem

omit [XHostV] [AllocModel] in
theorem cnt_ne [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 x (.lit 1)) (.lit c))).eval E = true)
    (hx : x.eval E = BitVec.ofNat 64 a) : a + 1 ≠ c := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.neq_t h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

omit [XHostV] [AllocModel] in
theorem cnt_eq [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 x (.lit 1)) (.lit c))).eval E = false)
    (hx : x.eval E = BitVec.ofNat 64 a) (ha : a + 1 < 2 ^ 64) (hc : c < 2 ^ 64) : a + 1 = c := by
  have h1 := congrArg BitVec.toNat (NC7Conds.neq_f h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

end

end X86.Pilot.NC7Steps15
