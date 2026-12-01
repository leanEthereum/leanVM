module

public import X86.Auto.SBlockDefs
public import X86.Auto.SBlockWalks
public import X86.Auto.KeepFr
public import X86.Auto.ViewFn
public import X86.Auto.ViewLoop
public import X86.Auto.ViewEntry
public import X86.Auto.ViewLoad
public import X86.Auto.CalleesV
public import X86.Auto.EvArith
public import X86.Auto.CallKit
public import X86.Auto.Leaf
public meta import X86.Auto.SBlockWalks
public meta import X86.Sym

/-!
# `Sequences::block`, the `StackXf` path: the invariants and the entry

`Wr`: only the frame below the return slot and `out` written. The head (`I3`): `i` words of `out` written, the row
`(rp, rl)` in ghosts 30, 31 and `at` in 18. Back from `x_at` (`I4`): the word in ghost 32.
-/

namespace X86.Auto.SBlock

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Block_6b0bc3d6

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

def Wr (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d fun a => ∃ c ∈ [(W m, 200), (outP m, 512)], In c a

theorem entryH (hpre : PreV m) :
    At2H k m 200 [] c1 (fun _ _ => True) (entryG m 200 []) ⟨m, Host.addrOf k⟩ := by
  have h := At2H.entryH (k := k) (m0 := m) (fsz := 200) (rest := [(5, 32)]) (H := [(outP m, 512)])
    (hs := [(.var 8, .lit 512)]) (ret := cE.ret) (ro := ro m) (O := []) hpre.sep (by simp) ?_ (by simp) (by simp)
  · exact at2H_cut rfl h
  · rfl

theorem nwW (hpre : PreV m) : NoWrap (W m) 208 := hpre.sep.nw (W m, 208) (by simp [own])

omit [XHostV] [AllocModel] in
theorem nwP {b : BitVec 64} {o l : Nat} (hnw : NoWrap b 208) (h : o + l ≤ 208) (hl : 0 < l) :
    NoWrap (b + BitVec.ofNat 64 o) l := by
  unfold NoWrap at hnw ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem mapP (hpre : PreV m) {d : DataMem} (hk : Kept m.dmem d) {o l : Nat} (h : o + l ≤ 208) :
    Mapped d (W m + BitVec.ofNat 64 o) l :=
  ((hpre.sep.kept hk).map (W m, 208) (by simp [own])).shift h

omit [XHostV] [AllocModel] in
/-- `row`'s test as the Nat comparison, the products below `2 ^ 60`. -/
theorem bad_eq (l n len : BitVec 64) (hl : l.toNat < 2 ^ 60) (h : (l.toNat + 1) * n.toNat < 2 ^ 60) :
    (((l + 1) * n).ult (l * n) || len.ult ((l + 1) * n)) = decide (len.toNat < (l.toNat + 1) * n.toNat) := by
  have e0 : (l + 1).toNat = l.toNat + 1 := by
    rw [BitVec.toNat_add]
    show (l.toNat + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have e1 : ((l + 1) * n).toNat = (l.toNat + 1) * n.toNat := by
    rw [BitVec.toNat_mul, e0]; exact Nat.mod_eq_of_lt (by omega)
  have hmono : l.toNat * n.toNat ≤ (l.toNat + 1) * n.toNat := Nat.mul_le_mul_right _ (by omega)
  have e2 : (l * n).toNat = l.toNat * n.toNat := by
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have e3 : ¬ (l.toNat + 1) * n.toNat < l.toNat * n.toNat := by omega
  unfold BitVec.ult
  rw [e1, e2]
  simp [e3]

omit [XHostV] [AllocModel] in
theorem Wr.leaf {m : MachineData} {d d' : DataMem} (hw : Wr m d)
    (h : SameOutside d d' fun a => ∃ c ∈ [(fb m 200, 200)], In c a) : Wr m d' :=
  fun a ha =>
    (h a fun ⟨c, hc, hin⟩ => ha ⟨(W m, 200), by simp, by simp at hc; rw [hc] at hin; exact hin⟩).trans (hw a ha)

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop := g 18 = BitVec.ofNat 64 (atN m)

/-- Back from the row. -/
def I2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d.dmem ∧ g 30 = rp m ∧ g 31 = BitVec.ofNat 64 (rl m)

theorem rowPost (hpre : PreV1 m) {d d' : MachineData} (hq : WhirRow8.Post d d') (hdi : d.regs.get64 .rdi = wP m)
    (hsi : d.regs.get64 .rsi = sw m 3) (hdx : d.regs.get64 .rdx = sw m 1)
    (hcx : d.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m)) :
    d'.regs.get64 .rax = rp m ∧ d'.regs.get64 .rdx = BitVec.ofNat 64 (rl m) := by
  have ht := hpre.t1
  have hl := hpre.v.lLt
  have hr := hpre.v.row
  have e1 : rowL m = 2 * mI m := by unfold rowL; simp [ht]
  have e2 : rowN m = (sw m 1).toNat := by unfold rowN; simp [ht]
  have e3 : rowLen m = (sw m 3).toNat := by unfold rowLen wN; simp [ht]
  have e4 : rowBase m = wP m := by unfold rowBase; simp [ht]
  have e5 : esz m = 8 := by unfold esz; simp [ht]
  rw [e1] at hl hr
  rw [e2] at hr
  obtain ⟨h1, h2, -, -⟩ := hq
  have hlt : (BitVec.ofNat 64 (2 * mI m)).toNat = 2 * mI m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : WhirRow8.bad d = rowBad m := by
    unfold WhirRow8.bad rowBad
    rw [hcx, hdx, hsi, bad_eq _ _ _ (by rw [hlt]; exact hl) (by rw [hlt]; exact hr), hlt, e1, e2, e3]
  rw [hb] at h1 h2
  unfold rp rl
  rw [e4, e5, e1, e2]
  cases hbad : rowBad m
  · simp only [hbad, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · rw [h1, hdi, hcx, hdx]
      congr 1
      have hW : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
      have hmono : 2 * mI m * (sw m 1).toNat ≤ (2 * mI m + 1) * (sw m 1).toNat :=
        Nat.mul_le_mul_right _ (by omega)
      have e6 : (BitVec.ofNat 64 (2 * mI m) * sw m 1).toNat = 2 * mI m * (sw m 1).toNat := by
        rw [BitVec.toNat_mul, hlt]; exact Nat.mod_eq_of_lt (by omega)
      have e7 : (BitVec.ofNat 64 (2 * mI m) * sw m 1 * 8).toNat = 8 * (2 * mI m * (sw m 1).toNat) := by
        rw [BitVec.toNat_mul, e6]
        show (2 * mI m * (sw m 1).toNat * 8) % 2 ^ 64 = 8 * (2 * mI m * (sw m 1).toNat)
        rw [Nat.mul_comm (2 * mI m * (sw m 1).toNat) 8]
        exact Nat.mod_eq_of_lt (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [e7, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [h2, hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [hbad, ↓reduceIte] at h1 h2 ⊢
    exact ⟨h1, h2⟩

/-- `rowPost` for any variant but `FoldedXf`. -/
theorem rowPostG (hpre : PreV m) (htag : tagN m ≤ 1) {d d' : MachineData} (hq : WhirRow8.Post d d')
    (hdi : d.regs.get64 .rdi = wP m)
    (hsi : d.regs.get64 .rsi = sw m 3) (hdx : d.regs.get64 .rdx = sw m 1)
    (hcx : d.regs.get64 .rcx = BitVec.ofNat 64 (rowL m)) :
    d'.regs.get64 .rax = rp m ∧ d'.regs.get64 .rdx = BitVec.ofNat 64 (rl m) := by
  have hl := hpre.lLt
  have hr := hpre.row
  have e2 : rowN m = (sw m 1).toNat := by unfold rowN; simp [htag]
  have e3 : rowLen m = (sw m 3).toNat := by unfold rowLen wN; simp [htag]
  have e4 : rowBase m = wP m := by unfold rowBase; simp [htag]
  have e5 : esz m = 8 := by unfold esz; simp [htag]
  rw [e2] at hr
  obtain ⟨h1, h2, -, -⟩ := hq
  have hlt : (BitVec.ofNat 64 (rowL m)).toNat = rowL m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : WhirRow8.bad d = rowBad m := by
    unfold WhirRow8.bad rowBad
    rw [hcx, hdx, hsi, bad_eq _ _ _ (by rw [hlt]; exact hl) (by rw [hlt]; exact hr), hlt, e2, e3]
  rw [hb] at h1 h2
  unfold rp rl
  rw [e4, e5, e2]
  cases hbad : rowBad m
  · simp only [hbad, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · rw [h1, hdi, hcx, hdx]
      congr 1
      have hW : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
      have hmono : rowL m * (sw m 1).toNat ≤ (rowL m + 1) * (sw m 1).toNat :=
        Nat.mul_le_mul_right _ (by omega)
      have e6 : (BitVec.ofNat 64 (rowL m) * sw m 1).toNat = rowL m * (sw m 1).toNat := by
        rw [BitVec.toNat_mul, hlt]; exact Nat.mod_eq_of_lt (by omega)
      have e7 : (BitVec.ofNat 64 (rowL m) * sw m 1 * 8).toNat = 8 * (rowL m * (sw m 1).toNat) := by
        rw [BitVec.toNat_mul, e6]
        show (rowL m * (sw m 1).toNat * 8) % 2 ^ 64 = 8 * (rowL m * (sw m 1).toNat)
        rw [Nat.mul_comm (rowL m * (sw m 1).toNat) 8]
        exact Nat.mod_eq_of_lt (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [e7, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [h2, hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [hbad, ↓reduceIte] at h1 h2 ⊢
    exact ⟨h1, h2⟩

theorem tagNe0 (hpre : PreV1 m) {x : BitVec 64} (e : x = sw m 0) (hc : x = 0#64) : False := by
  have ht := hpre.t1
  unfold tagN at ht
  rw [← e, hc] at ht
  first | done | exact absurd ht (by decide)

theorem tagNe1 (hpre : PreV1 m) {x : BitVec 64} (e : x = sw m 0) (hc : ¬x.toNat % 4294967296 = 1 ∧ x ≠ 0#64) :
    False := by
  have ht := hpre.t1
  unfold tagN at ht
  rw [← e] at ht
  exact hc.1 (by rw [ht])

theorem step0 (hp : Placed code k) (hpre : PreV1 m)
    (hrow : Spec (Labels.label X86.Code.F.Whir_lanes_row_47b037e3.sym) WhirRow8.Pre WhirRow8.Post) :
    Eventually stepX (fun st' => ∃ g, At2H k m 200 [] c2 (I2 m) g st') ⟨m, Host.addrOf k⟩ := by
  have hE := entryH (k := k) hpre.v
  have e0 : (Sym.load 1 0 8).eval (c1.envAt k (entryG m 200 []) m) = sw m 0 :=
    ev_load (b := selfP m) rfl (hpre.v.sep.map (selfP m, 32) (by simp [own])) (by decide)
  refine hE.walk hp w1 (by walk_ret) ?_
  auto_leaves cut (
    auto_no [e0]
    all_goals (first | exact tagNe0 hpre e0 hc | exact tagNe1 hpre e0 hc)) call (
    auto_callW hE hrow ok12 (I2 m)
    all_goals
      auto_args hE hm [.rdi, .rsi, .rdx, .rcx, .rsp] with (W m)
    · have hsp' : rspOf st1.data = W m + BitVec.ofNat 64 120 := hsp
      exact ⟨by rw [hsp']; exact mapP hpre.v hk (o := 120) (l := 8) (by omega),
        by rw [hsp']; exact nwP (nwW hpre.v) (o := 120) (l := 8) (by omega) (by omega)⟩
    · exact ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩
    · have hEv : ∀ {o : Nat}, o + 8 ≤ 32 → (c1.envAt k (entryG m 200 []) m).load 1 o 8 =
          word m.dmem (selfP m + BitVec.ofNat 64 o) := fun {o} ho =>
        ev_load (b := selfP m) rfl (hpre.v.sep.map (selfP m, 32) (by simp [own])) ho
      have hl := hpre.v.lLt
      have ht := hpre.t1
      have hmI : mI m < 2 ^ 59 := by
        have : rowL m = 2 * mI m := by unfold rowL; simp [ht]
        omega
      have hcx' : reg st1.data .rcx = BitVec.ofNat 64 (2 * mI m) := by
        rw [show reg st1.data .rcx = _ from hcx]
        apply BitVec.eq_of_toNat_eq
        show ((reg m .rsi).toNat + (reg m .rsi).toNat) % 2 ^ 64 = (2 * mI m) % 2 ^ 64
        unfold mI; omega
      have hrow := rowPost hpre hq (hdi.trans (hEv (o := 16) (by decide))) (hsi.trans (hEv (o := 24) (by decide)))
        (hdx.trans (hEv (o := 8) (by decide))) hcx'
      have hW1 : Wr m st1.data.dmem := Wr.leaf (SameOutside.refl _ _) (At2H.leafFr hE rfl hm (by decide +kernel))
      unfold I2 Keep
      auto_ghosts
      refine ⟨?_, ?_, hrow.1, hrow.2⟩
      · show reg m .rcx * 64#64 = BitVec.ofNat 64 (atN m)
        apply BitVec.eq_of_toNat_eq
        have := hpre.v.hLt
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
        show ((reg m .rcx).toNat * 64) % 2 ^ 64 = (64 * (reg m .rcx).toNat) % 2 ^ 64
        rw [Nat.mul_comm]
      · rw [← hq.2.2.1] at hW1; exact hW1)

end

end

end X86.Auto.SBlock
