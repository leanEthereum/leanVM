module

public import X86.Pilot.NC3Entry
public import X86.Pilot.RustAllocNN
public import X86.Pilot.Memset
public import X86.Cfg.Tac2

/-!
# `product::polynomial`'s pool task (`New_call_3`): the sums' allocation

The item kept through writes in `Z` (`it_keep`); an item's head to `posix_memalign` and back (`istep`, to 43), the
result checked and the sums zeroed by `memset` (`astep`, to 52).
-/

namespace X86.Pilot.NC3Item

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem in_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

omit [AllocModel] in
/-- A block whose bytes were not data memory is apart from a range that was. -/
theorem fresh_apart {d0 : DataMem} {p a : BitVec 64} {n k : Nat}
    (hb : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) (hp : NoWrap p n) (hm : Mapped d0 a k) (hn : 0 < n)
    (hk : 0 < k) : Apart p n a k := by
  unfold NoWrap at hp
  unfold Apart
  rcases Nat.le_total a.toNat p.toNat with h | h
  · by_cases hc : a.toNat + k ≤ p.toNat
    · exact .inr hc
    have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm (p.toNat - a.toNat) (by omega)
    have h0 := hb 0 hn
    rw [BitVec.add_zero] at h0
    rw [e, h0] at h1
    exact absurd h1 (by decide)
  · by_cases hc : p.toNat + n ≤ a.toNat
    · exact .inl hc
    have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm 0 hk
    have h0 := hb (a.toNat - p.toNat) (by omega)
    rw [e] at h0
    rw [BitVec.add_zero, h0] at h1
    exact absurd h1 (by decide)

omit [AllocModel] in
/-- A zero-filled range reads as zero words. -/
theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

omit [AllocModel] in
theorem eax0 {x : BitVec 64} (h : x.toNat % 2 ^ 32 = 0) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0 = true := by
  have h32 : low .W32 x = 0 := BitVec.eq_of_toNat_eq (by rw [low, BitVec.toNat_setWidth]; exact h)
  simp only [CmpOp.apply, BinOp.apply, h32, BitVec.and_self]
  rfl

section
variable [XHost]

/-- What writes in `Z` miss: the caller's words. -/
theorem ws_avoidZ {m : MachineData} (hpre : Pre m) {d : DataMem} (hkd : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hX : ∀ p, X p → Z m d p) : ∀ p ∈ ws m, ∀ j < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  intro p hp j hj h
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have ha : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (SA m).toNat + p.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hs := stk_out hpre hkd (p := SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ⟨by omega, by omega⟩
  rcases hX _ h with ⟨⟨-, hx⟩, -⟩ | hx | hx
  · omega
  · exact hs.1 hx
  · exact hs.2 hx

/-- **The item**, through writes in `Z` (relative to the item's head) missing the item's index. -/
theorem it_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st st' : MachineState}
    (hI : It c m i d0 st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → Z m d0 p)
    (h72 : ∀ p, X p → Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat)
    (hrsp : rspOf st'.data = F m + BitVec.ofNat 64 32)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hr14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : It c m i d0 st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  refine ⟨hI.ge, hI.lt, hrsp, fx_keep hpre hI.fx hI.k0 hf hX hrbp hrbx hr13 hr14 hdf hk, ?_, hI.dn, hI.k0,
    hI.kd.trans hk, (hI.fr.trans hf).mono fun q h => h.elim id fun h => ?_⟩
  · refine (fw_keep hpre hf (o := 72) (by decide) fun p hp => ?_).trans hI.w72
    by_cases hin : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864
    · have hs := stk_out hpre hI.k0 hin
      rcases hX p hp with ⟨hl, -⟩ | hx | hx
      · exact h72 p hp hl
      · exact absurd hx hs.1
      · exact absurd hx hs.2
    · omega
  · rcases hX q h with ⟨⟨a, b⟩, -⟩ | hx | hx
    · exact .inl (inT0 hpre ⟨a, by omega⟩)
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)

/-! ## `posix_memalign` -/

theorem f10984 {m : MachineData} (hpre : Pre m) : (F m + BitVec.ofNat 64 10984).toNat = (F m).toNat + 10984 :=
  f_add hpre (by decide)

/-- **An item's head**: `posix_memalign` of the sums. -/
theorem istep {k : Nat} (hp : Placed code k)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk) {c : Cf} {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H36 k c m i st) :
    Eventually (stepX) (fun st' => ∃ sp, A43 k c m i st.data.dmem sp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SI st.data := by match_auto using [SI, fr] [hI.rsp, hI.fx.rbp]
  ok_split wI_ok with hc hdi hsi hdx hkp hs0 hww hrg
  unfold kp at hkp
  walk_leaves hp wI hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 10984, 10992)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 10984 := by reg_auto []
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 32 := reg_of hm1 hsi
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 49152 := reg_of hm1 hdx
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
  have h109 := f10984 hpre
  have hwin : (win st1.data).toNat + stack = (F m).toNat + 24 := by
    have hFl := (F m).isLt
    have hs : stack % 2 ^ 64 = stack := Nat.mod_eq_of_lt (by omega)
    unfold win; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hs, hsp1, hF24]
    omega
  have gK := hpre.gK
  have k0 := hpre.kNw
  unfold Apart KN at gK
  unfold NoWrap KN at k0
  have bw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bw
  have hk01 := hk.trans hk1
  have hmw : Mapped st1.data.dmem (win st1.data) (stack + 8) :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by unfold KN; omega)).of_kept hk01
  have e8 : (F m + BitVec.ofNat 64 10984).toNat + 8 = (F m).toNat + 10992 := by rw [h109]
  have hmp : Mapped st1.data.dmem (F m + BitVec.ofNat 64 10984) 8 :=
    (mapped_sub hmF (by unfold NoWrap; exact hnF) (Nat.le_trans (Nat.le_add_right _ 10984) (Nat.le_of_eq h109.symm))
      (by rw [e8]; omega_only [])).of_kept hk1
  have hnw109 : (F m + BitVec.ofNat 64 10984).toNat + 8 ≤ 2 ^ 64 :=
    by rw [e8]; omega_only [hnF]
  have hPre : PosixMemalignPre st1.data :=
    ⟨⟨by rw [hsp1, hF24]; omega, hmw, by unfold NoWrap; omega, by unfold Apart; omega, hdf1⟩,
      by show Mapped _ (st1.data.regs.get64 .rdi) 8; rw [hdi1]; exact hmp,
      by show NoWrap (st1.data.regs.get64 .rdi) 8; rw [hdi1]; exact hnw109,
      by show Apart (st1.data.regs.get64 .rdi) 8 _ _; rw [hdi1]; unfold Apart; rw [h109]; omega,
      by show Apart (st1.data.regs.get64 .rdi) 8 _ _; rw [hdi1]; unfold Apart; rw [h109]; omega⟩
  -- The callee's bytes: the slot, the new block (not data memory before), the registry, its stack.
  let X : BitVec 64 → Prop := fun q => InRange (F m + BitVec.ofNat 64 10984) 8 q ∨ st1.data.dmem.get? q = none ∨
    InRange base size q ∨ InRange (win st1.data) stack q
  have hQ : ∀ d', RustAllocNN.PmOk st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := by
    rintro d' ⟨⟨h1, -, hsv⟩, hax⟩
    obtain ⟨-, hFr, -, -, hAF⟩ := h1 hax
    refine ⟨hAF.mono fun q h => ?_, hsv⟩
    rcases h with (h | h) | h | h
    · exact .inl (by rw [← hdi1]; exact h)
    · obtain ⟨j, hj, rfl⟩ := in_off h
      exact .inr (.inl (hFr.2.1 j hj))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hkd1 : Kept st.data.dmem st1.data.dmem := hk1
  have hXZ : ∀ q, X q → Z m st.data.dmem q ∧ (Lo m q → q.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ q.toNat) := by
    intro q h
    rcases h with h | h | h | h
    · rw [inRange_iff hnw109, h109] at h
      exact ⟨.inl ⟨⟨by omega, by omega⟩, by unfold Cs; omega⟩, fun _ => by omega⟩
    · refine ⟨.inr (.inr ?_), fun ⟨a, b⟩ => absurd h (stk_out hpre hk01 ⟨a, by omega⟩).2⟩
      cases hq : st.data.dmem.get? q with
      | none => rfl
      | some v => have := hkd1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
    · refine ⟨.inr (.inl h), fun ⟨a, b⟩ => absurd h (stk_out hpre hk01 ⟨a, by omega⟩).1⟩
    · rw [inRange_iff (by omega)] at h
      exact ⟨.inl ⟨⟨by omega, by omega⟩, by unfold Cs; omega⟩, fun _ => by omega⟩
  refine CallFrame.step (env := E) hF1.cf hpc1 hpm hPre (X := X) hQ
    (ws_avoidZ hpre hk fun q h => (hXZ q h).1)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨word st2.data.dmem (F m + BitVec.ofNat 64 10984), ?_⟩
  have hS2 := (hQ _ hq).1
  obtain ⟨⟨h1, -, hsv⟩, hax⟩ := hq
  obtain ⟨hne, hFr, hal, -, -⟩ := h1 hax
  simp -failIfUnchanged only [reg] at hne hFr hal hax
  rw [hdi1] at hne hFr hal
  rw [hdx1] at hFr
  rw [hsi1] at hal
  refine ⟨hpc2, it_keep hpre hI (hf1.trans hS2) (fun q h => h.elim (fun h => .inl (hX1 q h))
      fun h => (hXZ q h).1) (fun q h hl => h.elim (fun h => limF_av (lo := 72) (hi := 80) (by decide) q h)
      fun h => (hXZ q h).2 hl) (by rw [rsp_back hsp1 hsp2]) ?_ ?_ ?_ ?_
      (hcf2.df.trans hI.fx.cf.df.symm) (hk1.trans hsv.2.1), hax, rfl,
    ⟨hne, hFr.1, hFr.2.2.1, hFr.2.2.2, fun b hb => ?_⟩, hal (by decide) (by decide)⟩
  · rw [hcs2 .rbp rfl]; exact hrbp1
  · rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp)
  · rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)
  · rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp)
  · have h0 := hFr.2.1 b hb
    cases hq : st.data.dmem.get? (word st2.data.dmem (F m + BitVec.ofNat 64 10984) + BitVec.ofNat 64 b) with
    | none => rfl
    | some v => have := hkd1 _ (by rw [hq]; rfl); rw [h0] at this; exact absurd this (by decide)

end

end

end X86.Pilot.NC3Item
