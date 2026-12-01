module

public import X86.Pilot.NC7Steps10

/-!
# `New_call_7`: the committed rows transposed

145 (`K145`): block `w`'s count to frame word 32, `transpose64` on the rows at `G + 184` (its window the 96 bytes
below the frame), to 150 (`K150`): the rows are the state's words of lane `l`, block `w`.
-/

namespace X86.Pilot.NC7Steps11

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Facts1

@[expose] public section

/-- `transpose64`'s symbol. -/
def trL : Label := "_RNvNtCs115nMNGgPDe_17stable_keccak_gkr7witness11transpose64"

variable [XHostV] [AllocModel]

/-- The frame's bytes are not in the 96 bytes below it. -/
theorem below_notIn {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 41720) :
    ¬InRange (G m - BitVec.ofNat 64 96) 96 (G m + BitVec.ofNat 64 o) := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 96).toNat = (G m).toNat - 96 := toNat_below (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The 96 bytes below the frame are in the windows. -/
theorem below_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (G m - BitVec.ofNat 64 96) 96 q) :
    InRange (WB m) (WIN + 41712) q := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 96).toNat = (G m).toNat - 96 := toNat_below (by omega)
  have hn := hpre.fNw
  unfold NoWrap at hn
  simp only [← Nat.add_assoc] at hn
  have h2 : (WB m).toNat + (WIN + 41712) ≤ 2 ^ 64 := by rw [← Nat.add_assoc]; omega
  rw [inRange_iff (by rw [hb]; omega), hb] at h
  rw [inRange_iff h2, ← Nat.add_assoc]
  clear h2 hn
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize q.toNat = c at *
  omega

/-- **`transpose64`'s precondition** at the call from the frame: the rows at `G + 184`, RSP at `G`. -/
theorem tr_pre {m d : MachineData} (hpre : Pre m) {g : Nat} (hg : g ≤ eOf m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (XT m g)) (hdi : reg d .rdi = G m + BitVec.ofNat 64 184)
    (hsp : rspOf d = G m) : Transpose64.Pre d := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hB : Transpose64.B d = G m - BitVec.ofNat 64 96 := by unfold Transpose64.B; rw [hsp]
  have ha : Transpose64.aOf d = G m + BitVec.ofNat 64 184 := hdi
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 96).toNat = (G m).toNat - 96 := toNat_below (by omega)
  have hr : (G m + BitVec.ofNat 64 184).toNat = (G m).toNat + 184 := toNat_add_ofNat _ _ (by omega)
  have hmT : Mapped m.dmem Transpose64.tbl 48 := fun i hi => by
    rw [hpre.tAt i (by rw [Transpose64.maskBytes_length]; exact hi)]
    rfl
  have hxT := notXT hpre hmT hpre.tNw hpre.fT hpre.oT hpre.rT hg
  have hT := hpre.fT
  have hTn := hpre.tNw
  have hn := hpre.fNw
  unfold Apart at hT
  unfold NoWrap at hTn hn
  simp only [← Nat.add_assoc] at hT hn
  refine ⟨?_, ?_, ?_, ?_, fun i h => ?_, hpre.tNw, ?_, ?_, ?_⟩
  · rw [ha]
    exact (mapG hpre hk).1.shift (by decide)
  · rw [ha]
    unfold NoWrap
    omega
  · rw [hB]
    refine (mapped_sub hpre.fMap hpre.fNw ?_ ?_).of_kept hk
    · rw [hb]
      omega
    · rw [hb]
      simp only [← Nat.add_assoc]
      omega
  · rw [hB]
    unfold NoWrap
    omega
  · rw [hf _ (hxT i (by rw [Transpose64.maskBytes_length] at h; exact h))]
    exact hpre.tAt i h
  · rw [ha, hB]
    unfold Apart
    omega
  · rw [ha]
    unfold Apart
    omega
  · rw [hB]
    unfold Apart
    omega

/-- **Committed inputs, the rows transposed** (150): row `i` is the state's word of lane `l`, position `i`, block
`w`; block `w + 1` in frame word 32. -/
structure K150 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 150)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  com : inW m 0 ≠ 0
  l25 : l < 25
  w8 : w < 8
  kl : KL m g sP l st.data
  w32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (w + 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (512 * g + 64 * w)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w))
  r13 : reg st.data .r13 = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rows : ∀ i < 64, word st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) =
    NC7Model.load (inpOf m) g (512 * l + 8 * i + w)
  st0 : Loaded m g sP l w st.data.dmem

omit [XHostV] [AllocModel] in
/-- The state's word of lane `l`, position `i`, block `w`: row `i` of the transposed instances. -/
theorem load_lw (inp : Lanes) (g l i w : Nat) (hi : i < 64) (hw : w < 8) :
    NC7Model.load inp g (512 * l + 8 * i + w) = tr (fun i' => inp (512 * g + 64 * w + i') l) i := by
  unfold NC7Model.load
  rw [show (512 * l + 8 * i + w) % 8 = w by omega, show (512 * l + 8 * i + w) / 8 / 64 = l by omega,
    show (512 * l + 8 * i + w) / 8 % 64 = i by omega]

end

end X86.Pilot.NC7Steps11
