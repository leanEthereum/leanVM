module

public import X86.Pilot.NewCall0SKit
public import X86.Pilot.HashTh
public import X86.Pilot.HasherUpdate
public import X86.Pilot.ImageFacts
public import X86.Pilot.HasherStream

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's read-only bytes and `Hasher::update`

The tuple and the image read as at the entry (`ro_get`, `tuple_bytes`, `rc_at`); the image apart from the stack window
(`rc_apart`); a call of `Hasher::update` on a hasher in the frame (`upd_call`), the hasher's value through it.
-/

namespace X86.Pilot.NewCall0SKit2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit
  X86.Pilot.HasherModel
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

theorem inRange_self' {a : BitVec 64} {i n : Nat} (h : i < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- An item of the image of a known size. -/
theorem find_size' {l : Label} {n : Nat} (h : ((X86.Code.image.find l).map fun p => usizes p.1) = some n) :
    ∃ ds a, X86.Code.image.find l = some (ds, a) ∧ usizes ds = n := by
  cases hf : X86.Code.image.find l with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    obtain ⟨ds, a⟩ := p
    exact ⟨ds, a, rfl, Option.some.inj h⟩

/-- A byte of an item of the image. -/
theorem imgByte_of' [XHostV] {l : Label} {n : Nat} (h : ((X86.Code.image.find l).map fun p => usizes p.1) = some n)
    (hn : n < 2 ^ 64) {i : Nat} (hi : i < n) : ImgByte ((Labels.label l).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨ds, a, hf, hs⟩ := find_size' h
  exact ⟨l, ds, a, hf, by rw [hs]; exact inRange_self' hi hn⟩

theorem rcImg : ((X86.Code.image.find rcL).map fun p => usizes p.1) = some 192 := by decide +kernel

/-- Inside a range apart from `b`'s: not `b`'s. -/
theorem not_in_of_apart {a b : BitVec 64} {n k j : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hab : Apart a n b k)
    (hj : j < n) : ¬InRange b k (a + BitVec.ofNat 64 j) := by
  unfold NoWrap at ha hb
  unfold Apart at hab
  rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
  omega

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- **A byte the task never writes**: data memory at the entry, outside the stack window, the registry and the
outputs, reads as at the entry. -/
theorem ro_get {st : MachineState} (h : SB m i d0 st) {q : BitVec 64} (hm : (m.dmem.get? q).isSome)
    (hZ : ¬InRange (Z m) (stack + KS + 8) q) (hB : ¬InRange base size q)
    (hO : ¬InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) q) : st.data.dmem.get? q = m.dmem.get? q := by
  have h0 : (d0.get? q).isSome := h.k0 q hm
  have hle : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left 48 (by have := h.rng.2; omega)
  rw [h.fr q (fun hq => hq.elim hZ fun hq => hq.elim hB fun hq => by rw [hq] at h0; exact absurd h0 (by decide)),
    h.m0 q (fun hq => ?_)]
  rcases hq with hq | hq | hq | hq
  · unfold InRange at hq hO
    exact hO (Nat.lt_of_lt_of_le hq hle)
  · exact hB hq
  · exact hZ hq
  · rw [hq] at hm
    exact absurd hm (by decide)

/-- A tuple byte reads as at the entry. -/
theorem tuple_get (hpre : Pre m) (hP : PS m) {st : MachineState} (h : SB m i d0 st) {j : Nat} (hj : j < 7804) :
    st.data.dmem.get? (sT m i + BitVec.ofNat 64 j) = m.dmem.get? (sT m i + BitVec.ofNat 64 j) := by
  obtain ⟨tM, tN, tZ, tB, tO⟩ := hP.tM i h.rng.1 h.rng.2
  have tN' : NoWrap (sT m i) 7804 := by unfold NoWrap; omega
  exact ro_get h (tM j hj) (not_in_of_apart tN' hpre.kNw tZ hj) (not_in_of_apart tN' base_nw tB hj)
    (not_in_of_apart tN' hpre.oNw tO hj)

/-- The tuple's bytes read as at the entry. -/
theorem tuple_bytes (hpre : Pre m) (hP : PS m) {st : MachineState} (h : SB m i d0 st) {o n : Nat}
    (hn : o + n ≤ 7804) :
    bytesOf st.data.dmem (sT m i + BitVec.ofNat 64 o) n = bytesOf m.dmem (sT m i + BitVec.ofNat 64 o) n :=
  List.map_congr_left fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, tuple_get hpre hP h (by have := List.mem_range.mp hj; omega)]

/-- An image byte reads as at the entry. -/
theorem img_get (hP : PS m) {st : MachineState} (h : SB m i d0 st) {q : BitVec 64} (hq : ImgByte q)
    (hm : (m.dmem.get? q).isSome) : st.data.dmem.get? q = m.dmem.get? q :=
  ro_get h hm (fun h' => hP.imgK q hq ⟨(Z m, stack + KS + 8), by simp only [List.mem_cons, true_or], h'⟩)
    (fun h' => hP.imgK q hq ⟨(base, size), by simp only [List.mem_cons, true_or, or_true], h'⟩)
    (fun h' => hP.imgK q hq ⟨(outE m (sOf m), 48 * (eOf m - sOf m)),
      by simp only [List.mem_cons, true_or, or_true], h'⟩)

/-- **The round constants**, as at the entry. -/
theorem rc_at (hP : PS m) {st : MachineState} (h : SB m i d0 st) :
    BytesAt st.data.dmem (tbl rcL) rcBytes := by
  have hb := (ImageFacts.keccakF_tables hP.img).1
  intro j hj
  have hj' : j < 192 := by rw [rcBytes_length] at hj; exact hj
  rw [img_get (q := tbl rcL + BitVec.ofNat 64 j) hP h (imgByte_of' rcImg (by decide) hj') (by rw [hb j hj]; rfl)]
  exact hb j hj

/-- **The round constants apart from a range of the stack window**. -/
theorem rc_apart (hpre : Pre m) (hP : PS m) {a : BitVec 64} {n : Nat} (h1 : (Z m).toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ (Z m).toNat + (stack + KS + 8)) (hn : 0 < n) : Apart (tbl rcL) 192 a n := by
  obtain ⟨ds, b, hf, hs⟩ := find_size' rcImg
  have hnw := hP.rcNw
  refine apart_of_out hnw (by decide) hn fun j hj hin => ?_
  have g4 := (geo hpre).2.2.2.2.1
  refine hP.imgK _ ⟨rcL, ds, b, hf, by rw [hs]; exact hin⟩
    ⟨(Z m, stack + KS + 8), by simp only [List.mem_cons, true_or], ?_⟩
  unfold NoWrap at hnw
  rw [inRange_iff g4, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A call of `Hasher::update`** on the hasher at `SP m + o` (in the frame, apart from the hints' header and the
frame's words) with `len` bytes from `a`, from a machine at the call whose bytes are `st`'s but the stack's. -/
theorem upd_call {k p' : Nat} {env : Env} (hpre : Pre m) (hP : PS m) {st st1 : MachineState} {hs : List Strm}
    (hsh : SH m i d0 hs st) {Y1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem Y1)
    (hY1 : ∀ q, Y1 q → StkY m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {o : Nat} (ho : 120 ≤ o) (ho' : o + 360 ≤ 3392)
    (hxo : ∀ o' ∈ xbO, 16 + o + 344 ≤ o' ∨ o' + 8 ≤ 16 + o)
    (hrdi : st1.data.regs.get64 .rdi = SP m + BitVec.ofNat 64 o) {a : BitVec 64} {len : Nat}
    (hrsi : st1.data.regs.get64 .rsi = a) (hrdx : (st1.data.regs.get64 .rdx).toNat = len)
    (haM : Mapped st1.data.dmem a len) (haN : a.toNat + len < 2 ^ 64)
    (has : Apart (SP m + BitVec.ofNat 64 o) 344 a len) (haF : Apart a len (R m - BitVec.ofNat 64 472) 488)
    {inp : List UInt8} (hv : HVs st1.data.dmem (SP m + BitVec.ofNat 64 o) inp)
    (hspec : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post)
    (hpc1 : Stop.Ok env k st1 (.call HashTh.updL p')) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + p') → rspOf st2.data = SP m →
      SH m i d0 hs st2 → HVs st2.data.dmem (SP m + BitVec.ofNat 64 o) (inp ++ bytesOf st1.data.dmem a len) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + o ≤ q.toNat ∧
        q.toNat < (R m).toNat + 16 + o + 344 ∨ (R m).toNat - 472 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      Eventually (stepX) Q st2) :
    Eventually (stepX) Q st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hS : (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + 16 + o := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hF : (HasherUpdate.F st1.data).toNat = (R m).toNat - 472 := by
    unfold HasherUpdate.F
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hF' : HasherUpdate.F st1.data = R m - BitVec.ofNat 64 472 := by
    apply BitVec.eq_of_toNat_eq
    rw [hF, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hkm : Kept m.dmem st1.data.dmem := hsh.sb.cf.kept.trans hk1
  have hself : HasherUpdate.selfOf st1.data = SP m + BitVec.ofNat 64 o := hrdi
  have hdat : HasherUpdate.dataOf st1.data = a := hrsi
  have hlen : HasherUpdate.lenOf st1.data = len := hrdx
  have hrc : BytesAt st1.data.dmem (tbl rcL) rcBytes := fun j hj => by
    have hj' : j < 192 := by rw [rcBytes_length] at hj; exact hj
    have hnw := hP.rcNw
    unfold NoWrap at hnw
    rw [hf1 _ fun hy => ?_]
    · exact rc_at hP hsh.sb j hj
    obtain ⟨y1, y2, -, -⟩ := hY1 _ hy
    obtain ⟨ds, b, hf, hs⟩ := find_size' rcImg
    refine hP.imgK (tbl rcL + BitVec.ofNat 64 j) ⟨rcL, ds, b, hf, by rw [hs]; exact inRange_self' hj' (by decide)⟩
      ⟨(Z m, stack + KS + 8), by simp only [List.mem_cons, true_or], ?_⟩
    rw [inRange_iff g4]
    omega
  have hn136 : HasherUpdate.nOf st1.data < 136 := by
    unfold HasherUpdate.nOf
    rw [hself, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.len; omega)]
    exact hv.len
  have hpre1 : HasherUpdate.Pre st1.data := by
    refine ⟨hn136, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf1.trans (hsh.sb.cf.df.trans hpre.df), ?_, ?_, ?_, hrc,
      hP.rcNw, ?_, ?_⟩
    · rw [hself]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hself]
      unfold NoWrap
      omega
    · rw [hdat, hlen]
      exact haM
    · rw [hdat, hlen]
      unfold NoWrap
      omega
    · rw [hdat, hlen]
      exact haN
    · rw [hsp1, hR8]
      omega
    · exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · unfold NoWrap
      omega
    · rw [hsp1, hR8]
      omega
    · rw [hself, hdat, hlen]
      exact has
    · rw [hself]
      unfold Apart
      omega
    · rw [hdat, hlen, hF']
      exact haF
    · rw [hself]
      exact rc_apart hpre hP (by omega) (by omega) (by decide)
    · exact rc_apart hpre hP (by omega) (by omega) (by decide)
  refine call_leaf hpc1 hspec hpre1 fun st2 hpc2 hsp2 hQ => ?_
  have hv2 := update_val (by rw [hself]; exact hv) hQ
  obtain ⟨-, -, -, -, hf2, hsv⟩ := hQ
  have hd : dataB st1.data = bytesOf st1.data.dmem a len := by
    unfold dataB
    rw [hdat, hlen]
  rw [hself, hd] at hv2
  rw [hself] at hf2
  rw [hF'] at hf2
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hfn : SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + o ≤ q.toNat ∧
      q.toNat < (R m).toNat + 16 + o + 344 ∨ (R m).toNat - 472 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :=
    hf2.mono fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff (by omega), hS] at hq
        exact .inl hq
      · rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
          BitVec.toNat_ofNat] at hq
        exact .inr (by omega)
  refine cont st2 hpc2 hsp (sh_stack hpre hsh (hf1.trans hfn) (fun q hq => ?_) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) hsp) ?_ hsv.1 hfn
  · rcases hq with hq | hq
    · exact hY1 q hq
    · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
      have := hxo o' ho'
      have : 832 ≤ o' := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      omega
  · unfold HVs
    rw [← updM_append]
    exact hv2

end

end X86.Pilot.NewCall0SKit2
