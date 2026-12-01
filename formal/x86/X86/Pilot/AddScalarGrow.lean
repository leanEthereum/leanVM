module

public import X86.Pilot.AddScalarAbs
public import X86.Code.F.Grow_one_24935e26
public meta import X86.Code.F.Add_scalar_364b598d
public meta import X86.Sym

/-!
# `ProverState::add_scalar`: the capacity test and `grow_one`

Back from `absorb` (`Hd`): the store's point when the stream has room (`noGrow`), else the call to `grow_one`
(`callPre` its precondition) and the state it returns (`afterCall`), both reaching `St`.
-/

namespace X86.Pilot.AddScalar

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddScalarWalks
  X86.Code.F.Add_scalar_364b598d

@[expose] public section

def growL : Label := X86.Code.F.Grow_one_24935e26.sym

theorem cap_test [Labels] {E : Env} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h1 : E.load 1 16 8 = BitVec.ofNat 64 a) (h2 : E.load 1 0 8 = BitVec.ofNat 64 b) :
    (SBool.not (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval E = !decide (a = b) := by
  show (!(CmpOp.apply .eq .W64 (E.load 1 16 8) (E.load 1 0 8))) = _
  rw [h1, h2, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem self_ptr (m : MachineData) : vOf m + BitVec.ofInt 64 (-232) = selfOf m := by
  unfold vOf
  rw [BitVec.add_assoc, show BitVec.ofNat 64 232 + BitVec.ofInt 64 (-232) = 0#64 by decide, BitVec.add_zero]

/-- Bytes of `a` from `o'` miss the part from `o` of `n` bytes below them. -/
theorem off_out {a : BitVec 64} {N o n o' i : Nat} (ha : a.toNat + N ≤ 2 ^ 64) (h1 : o + n ≤ o' + i)
    (h2 : o' + i < N) : ¬InRange (a + BitVec.ofNat 64 o) n (a + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

variable [AllocModel] [XHostV]

/-- `absorb`'s and the pushes' frame. -/
def XH (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m + BitVec.ofNat 64 24) 208 q ∨ InRange (W 384 m) (stack + 384) q

/-- A part of `self` from `o` misses `XH`'s window. -/
theorem self_outW {m : MachineData} (hpre : Pre m) {o i : Nat} (hi : o + i < 256) :
    ¬InRange (W 384 m) (stack + 384) (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -⟩ := geo hpre
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [w0]),
    toNat_add_ofNat _ _ (by omega_only [s0, hi])]
  omega_only [sW, hi, s0]

theorem hdr_outH {m : MachineData} (hpre : Pre m) : ∀ i < 24, ¬XH m (vOf m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -⟩ := geo hpre
  intro i hi h
  unfold vOf at h
  rcases h with h | h
  · exact off_out (N := 256) s0 (by omega) (by omega) h
  · exact self_outW hpre (o := 232) (i := i) (by omega) h

theorem base_outH {m : MachineData} (hpre : Pre m) : ∀ i < size, ¬XH m (base + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, -⟩ := geo hpre
  intro i hi h
  rcases h with h | h
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [s0])]; omega_only [s0]),
      toNat_add_ofNat _ _ (by omega_only [s0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, sG, hi]
  · rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, wG, hi]

theorem blk_outH {m : MachineData} (hpre : Pre m) (hc : capM m ≠ 0) :
    ∀ i < capM m * 16, ¬XH m (ptrM m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -⟩ := geo hpre
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  have bS := hpre.bS hc
  unfold NoWrap at o4
  unfold Apart at bW bS
  unfold capM ptrM at *
  intro i hi h
  rcases h with h | h
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [s0])]; omega_only [s0]),
      toNat_add_ofNat _ _ (by omega_only [s0]), toNat_add_ofNat _ _ (by omega_only [o4, hi])] at h
    omega_only [h, bS, hi]
  · rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [o4, hi])] at h
    omega_only [h, bW, hi]

/-- The header and the registry, kept since the entry. -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (XH m))
    (hk : Kept m.dmem d) :
    VecAt d (vOf m) 16 ∧ word d (vOf m) = word m.dmem (vOf m) ∧ ptrAt d (vOf m) = ptrM m ∧
      lenAt d (vOf m) = lenM m ∧ ∀ q, live d q = live m.dmem q := by
  have ho := hdr_outH hpre
  have hv0 : word d (vOf m) = word m.dmem (vOf m) := hfr.word fun i hi => ho i (by omega)
  have hw : ∀ o, o + 8 ≤ 24 → word d (vOf m + BitVec.ofNat 64 o) = word m.dmem (vOf m + BitVec.ofNat 64 o) :=
    fun o ho' => hfr.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ho _ (by omega)
  have hv8 : ptrAt d (vOf m) = ptrM m := hw 8 (by decide)
  have hv16 : lenAt d (vOf m) = lenM m := by unfold lenAt lenM lenAt; rw [hw 16 (by decide)]
  have hl : ∀ q, live d q = live m.dmem q := GrowKit.live_of_same hfr (base_outH hpre)
  exact ⟨hpre.vec.keep hv0 hv8 hv16 hl hk, hv0, hv8, hv16, hl⟩

omit [XHostV] in
theorem Hd.move {m : MachineData} {st st' : MachineState} (h : Hd m st)
    (hr : ∀ q ∈ [Reg64.r13, .r14, .r15, .rbp], reg st'.data q = reg st.data q) (hbx : reg st'.data .rbx = selfOf m)
    (hsp : rspOf st'.data = rspOf st.data) (hd : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df) :
    Hd m st' :=
  ⟨hbx, (hr _ (by simp)).trans h.r14, (hr _ (by simp)).trans h.r15, (hr _ (by simp)).trans h.rbp,
    (hr _ (by simp)).trans h.r13, hsp.trans h.rsp,
    ⟨by rw [hd]; exact h.cf.words, hdf.trans h.cf.df, by rw [hd]; exact h.cf.kept⟩, by rw [hd]; exact h.fr,
    by rw [hd]; exact h.lanes, by rw [hd]; exact h.cnt⟩

omit [AllocModel] [XHostV] in
theorem if_neg' {c : Nat} {x : Nat} (h : c ≠ 0) : (if c = 0 then 0 else x) = x := by
  split
  · next h' => exact absurd h' h
  · rfl

/-- **Room in the stream**: the store's point, nothing moved. -/
theorem noGrow {m : MachineData} (hpre : Pre m) {st : MachineState} (hH : Hd m st)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (lenM m)) (hne : lenM m ≠ capM m) : St m st := by
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hH.fr hH.cf.kept
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  have hcap : capAt st.data.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  have hblk : blkM m = capM m * 16 := by unfold blkM blkAt; exact if_neg' hc
  have hout := blk_outH hpre hc
  refine ⟨hH.rbx, hH.r14, hH.r15, hH.rbp, hH.r13, h12, hH.rsp, hV, hv16,
    by rw [hcap]; unfold lenM capM at *; omega, ?_, ?_, ?_, ?_, hH.cf.words, hH.cf.df,
    KeptOut.of_kept hH.cf.kept _, hH.lanes, hH.cnt, hH.fr.mono fun q h => ?_⟩
  · rw [hv8]
    exact elems_keep hH.fr fun i hi => hout i (by unfold lenM capM at *; omega)
  · rw [hv8, hcap, hblk]
    exact Realloc.refl (by unfold capM ptrM at *; exact o4) fun q => hl q
  · rw [hv8, hcap]; exact hpre.bS hc
  · rw [hv8, hcap]; exact hpre.bW hc
  · rcases h with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr h))))

end

end X86.Pilot.AddScalar
