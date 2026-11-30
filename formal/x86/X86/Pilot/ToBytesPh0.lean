module

public import X86.Pilot.ToBytesS86
public import X86.Pilot.ToBytesWalksP1
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: its head

`ph0`: from `A102`, `w102` reads the phase's header and its first path's height and leaf width (the asserts' traps
excluded by `PhaseOk`), saves the phase's slots and enters the insertion with `distinct` empty (`A131 0`, capacity
0, the dangling pointer 8).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

theorem wN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt x.isLt).symm

theorem pA0 (m : MachineData) (p : Nat) : pA m p 0 = phP m p := by
  simp only [pA, Nat.mul_zero]
  exact BitVec.add_zero _

theorem phA_succ (m : MachineData) (p : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (phA m p) = phA m (p + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, phA]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

theorem pA_end (m : MachineData) (p : Nat) :
    BinOp.apply .add .W64 (phP m p) (BinOp.apply .mul .W64 (BitVec.ofNat 64 (phN m p)) (BitVec.ofNat 64 56)) =
      pA m p (phN m p) := by
  rw [mulN]
  simp only [BinOp.apply, low_W64, ext_W64, pA, Nat.mul_comm]

theorem dlI0 (m : MachineData) (p : Nat) : dlI m p 0 = [] := rfl

section
variable [AllocModel] [XHost]

/-- **The phase's head.** -/
theorem ph0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (st : MachineState)
    (hA : A102 k m p st) : Eventually (stepX) (fun st' => ∃ c q, A131 k m p 0 c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have h1 := hph.src
  have hP0 : PathOk m p 0 := hph.paths 0 hph.pos
  have h2 : Src m (phP m p) 48 := by
    have := hP0.src.part (o := 0) (l := 48) (by decide) (by decide)
    rwa [BitVec.add_zero, pA0] at this
  obtain ⟨a1, -, -⟩ := h1.frame hwin (by decide)
  obtain ⟨a2, -, -⟩ := h2.frame hwin (by decide)
  have hpos := hph.pos
  have a12 : Apart (phA m p) 24 (phP m p) 48 := hph.apA.mono (Nat.le_refl _) (by omega)
  unfold Apart at a1 a2 a12
  let E := Env.ofMachine st.data [(B G m, 288), (phA m p, 24), (phP m p, 48)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fM, fN⟩, ⟨h1.map.of_kept hk, h1.nw⟩, ⟨h2.map.of_kept hk, h2.nw⟩] [a1, a2, a12]
  have q8 : E.load 1 8 8 = phP m p := by
    rw [load_eq (r := 1) rfl (h1.map.of_kept hk) (by decide), h1.word hwin hM (by decide)]
    rfl
  have q16 : E.load 1 16 8 = BitVec.ofNat 64 (phN m p) := by
    rw [load_eq (r := 1) rfl (h1.map.of_kept hk) (by decide), h1.word hwin hM (by decide)]
    exact wN _
  have r16 : E.load 2 16 8 = BitVec.ofNat 64 (widthOf m p) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide), ← pA0]
    simp only [widthOf, path, pathAt, List.length_map, List.length_range]
    exact wN _
  have r40 : E.load 2 40 8 = BitVec.ofNat 64 (heightOf m p) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide), ← pA0]
    simp only [heightOf, path, pathAt, List.length_map, List.length_range]
    exact wN _
  have hle := hph.le
  have hht : heightOf m p ≤ 32 := hph.height
  have hwd : widthOf m p ≤ 64 := hph.width
  have hm : Match E S102 st.data := by
    match_with using [S102] [hA.rsp, hA.r14, hA.rsi] [hal]
  ok_split w102_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 ww rg
  walk_open hp w102 hwf hA.ip hm [q8, q16, r16, r40] [hpos, hle, hht, hwd] as st1 hm1 hc1 hpc1
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w102.S4.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [rg]; rfl) rfl ho
  have e2 : ∀ o, o + 8 ≤ 48 → word m.dmem (pA m p 0 + BitVec.ofNat 64 o) = E.load 2 o 8 := fun o ho => by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) ho, h2.word hwin hM ho, pA0]
  have hM2 : Mid G (ws131 m p 0 8#64 0) m (bs0 m p) st1.data := by
    refine Mid.sub (Mid.add (Mid.add (Mid.add (Mid.add (Mid.add (Mid.add (Mid.add (Mid.add hM1
      (o := 184) (v := phA m (p + 1)) ?_) (o := 96) (v := hW m p) ?_) (o := 200) (v := lW m p) ?_)
      (o := 144) (v := 0) ?_) (o := 152) (v := 8#64) ?_) (o := 160) (v := BitVec.ofNat 64 0) ?_)
      (o := 104) (v := BitVec.ofNat 64 (phN m p)) ?_) (o := 24) (v := pA m p (phN m p)) ?_) ?_
    · rw [hW1 184 (by decide), a16]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rsi) = _
      rw [hA.rsi, phA_succ]
    · rw [hW1 96 (by decide), a18]
      exact (e2 40 (by decide)).symm
    · rw [hW1 200 (by decide), a17]
      exact (e2 16 (by decide)).symm
    · rw [hW1 144 (by decide), a15]
      exact hA.rax
    · rw [hW1 152 (by decide), a14]
      rfl
    · rw [hW1 160 (by decide), a13]
      exact hA.rax
    · rw [hW1 104 (by decide), a12]
      exact q16
    · rw [hW1 24 (by decide), a11]
      show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 56)) = _
      rw [q8, q16, pA_end]
    · intro x hx
      simp only [ws131, wsQ, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx ⊢
      rcases hx with ((hx | hx | hx | hx | hx | hx | hx) | hx | hx) <;> simp [hx]
  refine .done _ ⟨0, 8#64, hpc1, hA.lt, hpos, (reg_of hm1 a6).trans (eval_ptr rfl 16), ?_, ?_, ?_, ?_, ?_,
    (reg_of hm1 a10).trans (eval_ptr rfl 36), ?_, ?_⟩
  · rw [reg_of hm1 a5]
    exact q8.trans (pA0 m p).symm
  · rw [reg_of hm1 a7]
    rfl
  · rw [reg_of hm1 a8]
    rfl
  · rw [reg_of hm1 a9]
    show BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 56) = _
    rw [q16, mulN, Nat.mul_comm]
  · rw [reg_of hm1 a3]
    exact q8
  · exact hM2
  · exact ⟨Nat.zero_le _, by decide, fun h => absurd rfl h, fun j hj => absurd hj (by simp [dlI0])⟩

end

end

end X86.Pilot.ToBytes
