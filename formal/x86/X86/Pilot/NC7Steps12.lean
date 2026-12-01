module

public import X86.Pilot.NC7Steps11
public import X86.Pilot.NC7Facts4

/-!
# `New_call_7`: the committed rows stored

150 (`K150`): the 64 rows to the state's column `sP + 4096 l + 8 w` (`col_store`), then the next block (121), the
next lane (111) or the inputs' end (238).
-/

namespace X86.Pilot.NC7Steps12

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Facts4

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- A lane's eight blocks loaded: the next lane's head. -/
theorem Loaded.next {m : MachineData} {g : Nat} {sP : BitVec 64} {l : Nat} {d : DataMem}
    (h : Loaded m g sP l 8 d) : Loaded m g sP (l + 1) 0 d := fun k hk => by
  rw [h k hk]
  have hiff : (k / 512 < l ∨ (k / 512 = l ∧ k % 8 < 8)) ↔ (k / 512 < l + 1 ∨ (k / 512 = l + 1 ∧ k % 8 < 0)) := by
    constructor <;> intro h' <;> omega
  simp only [hiff]

/-- The state's block apart from the frame, as numbers. -/
theorem s_frame {m : MachineData} (hpre : Pre m) {d : DataMem} {sP : BitVec 64} (hb : Blk m d sP 102400) :
    (G m).toNat + 41720 ≤ sP.toNat ∨ sP.toNat + 102400 ≤ (G m).toNat := by
  obtain ⟨e, -, -⟩ := nums hpre
  have hsa := blk_apart hpre hb (by decide)
  unfold Apart at hsa
  simp only [← Nat.add_assoc] at hsa
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  omega

/-- A frame byte is not in the state. -/
theorem frame_notS {m : MachineData} (hpre : Pre m) {d : DataMem} {sP : BitVec 64} (hb : Blk m d sP 102400)
    {o : Nat} (ho : o < 41720) : ¬InRange sP 102400 (G m + BitVec.ofNat 64 o) := by
  obtain ⟨-, hG, -⟩ := nums hpre
  have hs := s_frame hpre hb
  have hn := hb.nw
  unfold NoWrap at hn
  rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The column's store** (from 150): the task's facts, lane `l`'s block `w` loaded, the frame as it was. -/
theorem col_store {k : Nat} {m : MachineData} (hP : Pre m) {g : Nat} {sP uP : BitVec 64} {l w : Nat}
    {st : MachineState} (hK : K150 k m g sP uP l w st) {S : SState} {st1 : MachineState}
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
  have hl := hK.l25
  have hw := hK.w8
  have hsB := hK.tf.sB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  obtain ⟨hmG, -⟩ := mapG hP hK.tf.cf.kept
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
    hK.tf.cf.keep hf (fun p hp j hj h => frame_notS hP hsB (o := p.1 + j)
      (by have := inFrame_of (ws := wsB m g sP uP) (by simp [wsB, wsG, wsE, wsX]) p hp; omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact hS _ h)) hm1.df hk
  refine ⟨TF.step hP hK.tf hcf hsp hf (fun q h => .inr (hS q h)) hk fun h => frame_notS hP hsB (by decide) (hS _ h),
    Loaded.col hl hw hsB.nw hK.st0 hf (fun q h => h) fun i hi => ?_, hfw⟩
  have h1 := hm1.word hwf (r := 1) (sz := 4040) (o := 64 * i) (by rw [rg]; rfl) rfl (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [h1]
  have hci := List.all_eq_true.mp hcol i (List.mem_range.mpr hi)
  simp only [beq_iff_eq, Nat.zero_add] at hci
  rw [hci]
  show (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0) 0).load
    0 (184 + 8 * i) 8 = _
  rw [load_eq (r := 0) rfl hmG (by omega)]
  exact hK.rows i hi

omit [XHostV] [AllocModel] in
theorem ofNat_inj {a c : Nat} (h : BitVec.ofNat 64 a = BitVec.ofNat 64 c) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    a = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this

end

end X86.Pilot.NC7Steps12
