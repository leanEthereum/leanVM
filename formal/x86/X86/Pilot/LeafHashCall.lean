module

public import X86.Pilot.LeafHashDesc

/-!
# `LeafHasher::hash`: the call to `hash_many_from_state_uninit`

From a call leaf with the images in place (`AtC`), `hash_many`'s contract by `HashManyCall.desc`, its digests as
`leafH` (`HashBytesModel.finalAt_list` over the images, `HashMany.lanesAt_congr` for the state), and the state back
at directive 71 (`AtX`).
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.HashManyCall X86.Pilot.HashBytesModel
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

def hmL : Label := "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes27hash_many_from_state_uninit"

section
variable [AllocModel]

/-- The pushes and the return address, from `B`. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, m.regs.get64 .rbx), (88, m.regs.get64 .r12), (96, m.regs.get64 .r13), (104, m.regs.get64 .r14),
    (112, m.regs.get64 .r15), (120, m.regs.get64 .rbp), (128, word m.dmem (rspOf m))]

/-- The locals once the images are allocated: their pointer and length, `out`, `n`, `self`, the capacity. -/
def lw (m : MachineData) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, p), (24, BitVec.ofNat 64 (lenL m)), (32, otOf m), (40, nOf m), (48, sfOf m), (56, BitVec.ofNat 64 (lenL m))]

/-- Leaf `j`'s byte `o`. -/
def leafB (m : MachineData) (j o : Nat) : UInt8 := (leafL m.dmem (sfOf m) (rwOf m) j).getD o 0

/-- Digest `i` written. -/
def DoneL (m : MachineData) (d : DataMem) : Prop :=
  ∀ i < (nOf m).toNat, ∀ j < 4, word d (otOf m + BitVec.ofNat 64 (32 * i + 8 * j)) =
    (X86.Model.Keccak.lane (leafH m.dmem (sfOf m) (rwOf m) i) j).toBitVec

/-- At the call to `hash_many`, the images in place. -/
structure AtC (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  rdi : d.regs.get64 .rdi = p
  rsi : (d.regs.get64 .rsi).toNat = lenL m
  rdx : (d.regs.get64 .rdx).toNat = imOf m.dmem (sfOf m)
  rcx : d.regs.get64 .rcx = sfOf m
  r8 : d.regs.get64 .r8 = otOf m
  r9 : (d.regs.get64 .r9).toNat = 32 * (nOf m).toNat
  rbx : d.regs.get64 .rbx = p
  rsp : rspOf d = B m
  cf : CallFrame m (B m) (ws m) d
  lw : WordsAt d.dmem (B m) (lw m p)
  blk : Blk m p d.dmem
  img : ImgAt d.dmem p (imOf m.dmem (sfOf m)) (rbOf m.dmem (sfOf m)) (nOf m).toNat (nOf m).toNat (leafB m)
  fr : SameOutside m.dmem d.dmem (Fr m p)

variable [XHostV]

/-- Back from `hash_many` at directive 71: the digests written. -/
structure AtX (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 71)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = p
  cf : CallFrame m (B m) (ws m) st.data
  lw : WordsAt st.data.dmem (B m) (lw m p)
  blk : Blk m p st.data.dmem
  done : DoneL m st.data.dmem
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (otOf m) (32 * (nOf m).toNat) q ∨ Fr m p q)

/-- Image `i`'s digest over memory holding the images. -/
theorem fin_eq {m : MachineData} (hpre : Pre m) {p : BitVec 64} {d : MachineData} (h : AtC m p d) {i : Nat}
    (hi : i < (nOf m).toNat) :
    HashMany.finalAt d.dmem (sfOf m) (p + BitVec.ofNat 64 (i * imOf m.dmem (sfOf m))) (imOf m.dmem (sfOf m)) =
      leafH m.dmem (sfOf m) (rwOf m) i := by
  have hrb := hpre.rbI
  rw [finalAt_list (leafL_length hrb) fun o ho => ?_]
  · unfold leafH
    refine congrArg (digestL · _) (HashMany.lanesAt_congr h.fr fun o ho hx => ?_)
    have s1 := hpre.sNw
    have k1 := hpre.kNw
    obtain ⟨g0, g1, g2, g3⟩ := geo hpre
    have aK : Apart (sfOf m) 216 (KOf (rspOf m)) (stack + 3152) := by
      have := hpre.sK
      unfold Apart at this ⊢
      omega_only [this]
    rcases hx with hx | hx | hx
    · exact not_inRange_of_apart aK s1 (k1.mono (by omega)) (by omega) hx
    · exact not_inRange_of_apart hpre.sG s1 base_nw (by omega) hx
    · rcases Nat.eq_zero_or_pos (lenL m) with h0 | h0
      · unfold InRange at hx; omega
      · exact RustAlloc.not_fresh (h.blk.nz (by omega)).2.1 (hpre.sMap o (by omega)) hx
  · rw [← add_ofNat_add, Nat.mul_comm, h.img i hi o ho]
    simp only [show i < (nOf m).toNat from hi, true_or, ↓reduceIte]
    rfl


/-- A frame byte's place as a number. -/
theorem b_nat {m : MachineData} (hpre : Pre m) {a : Nat} (ha : a < 136) :
    (B m + BitVec.ofNat 64 a).toNat = (rspOf m).toNat - 128 + a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega), g1]

/-- **The call to `hash_many`**: the digests written, the state at directive 71. -/
theorem hmStep {k : Nat} (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post) {m : MachineData}
    (hpre : Pre m) {p : BitVec 64} {env : Env} {st : MachineState} (hpc : Stop.Ok env k st (.call hmL 71))
    (h : AtC m p st.data) : Eventually (stepX) (AtX k m p) st := by
  have hk := h.cf.kept
  have hD := desc hpre h.rdi h.rsi h.rdx h.rcx h.r8 h.r9 h.rsp (h.cf.df.trans hpre.df) hk h.blk h.fr
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have k1 := hpre.kNw
  have o1 := hpre.oNw
  have oK := hpre.oK
  have oG := hpre.oG
  unfold NoWrap at k1 o1
  unfold Apart at oK oG
  have hT : (HashMany.T st.data).toNat = (rspOf m).toNat - 3152 := by
    rw [t_nat (by rw [h.rsp, g1]; omega_only [g2]), h.rsp, g1]
    omega_only [g2]
  have hn : HashMany.nOf st.data = (nOf m).toNat := by
    unfold HashMany.nOf HashMany.olenOf
    rw [h.r9]
    omega
  have hout : HashMany.outOf st.data = otOf m := h.r8
  -- What `hash_many` writes misses the frame from its return address up.
  have hWr : ∀ a < 136, ¬HashMany.Wr st.data (HashMany.nOf st.data) (B m + BitVec.ofNat 64 a) := by
    intro a ha hx
    have e := b_nat hpre ha
    unfold HashMany.Wr at hx
    rw [hn, hout] at hx
    rcases hx with hx | hx
    · rw [inRange_iff o1] at hx
      omega_only [hx, e, oK, g0, g1, g2, ha]
    · rw [inRange_iff (by omega_only [hT, g2, g3])] at hx
      omega_only [hx, e, hT, g1, g2, ha]
  refine CallFrame.step h.cf hpc hhm (pre_of hD) (X := HashMany.Wr st.data (HashMany.nOf st.data))
    (fun _ hq => ⟨hq.2.1, hq.2.2⟩) (fun q hq j hj hx => ?_) fun st' hpc' hsp hq hcf hcs => .done _ ?_
  · have ho : 80 ≤ q.1 ∧ q.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    exact hWr _ (by omega) hx
  obtain ⟨hdone, hfr, hsv⟩ := hq
  have hX : ∀ q, HashMany.Wr st.data (HashMany.nOf st.data) q → InRange (otOf m) (32 * (nOf m).toNat) q ∨
      InRange (KOf (rspOf m)) (stack + 3152) q := fun q hx => by
    unfold HashMany.Wr at hx
    rw [hn, hout] at hx
    rcases hx with hx | hx
    · exact .inl hx
    · refine .inr ?_
      rw [inRange_iff (by omega_only [hT, g2, g3])] at hx
      rw [inRange_iff (by omega_only [g0, k1])]
      omega_only [hx, hT, g0, g2]
  refine ⟨hpc', rsp_back (o := 0) (h.rsp.trans (BitVec.add_zero _).symm) hsp, (hcs .rbx rfl).trans h.rbx, hcf,
    h.lw.keep hfr fun q hq j hj hx => ?_, h.blk.keep hfr (fun i hi hx => ?_) hsv.2.1, fun i hi j hj => ?_,
    (h.fr.trans hfr).mono fun q hq => ?_⟩
  · have ho : 16 ≤ q.1 ∧ q.1 ≤ 56 := by
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    exact hWr _ (by omega) hx
  · have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    have ei : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [hb, hi])
    rcases hX _ hx with hx | hx
    · rw [inRange_iff o1, ei] at hx
      omega_only [hx, oG, hi]
    · have kG := hpre.kG
      unfold Apart at kG
      rw [inRange_iff (by omega_only [k1]), ei] at hx
      omega_only [hx, kG, hi]
  · have hd := hdone i (by rw [hn]; exact hi) j hj
    rw [hout] at hd
    rw [hd]
    unfold HashMany.fin HashMany.inp
    have e1 : HashMany.stOf st.data = sfOf m := h.rcx
    have e2 : HashMany.lenOf st.data = imOf m.dmem (sfOf m) := h.rdx
    have e3 : HashMany.datOf st.data = p := h.rdi
    rw [e1, e2, e3, fin_eq hpre h hi]
  · rcases hq with hq | hq
    · exact .inr hq
    · exact (hX q hq).elim .inl fun h' => .inr (.inl h')

end

end

end X86.Pilot.LeafHash
