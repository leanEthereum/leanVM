module

public import X86.Pilot.ADGrind0

/-!
# `aggregate_deferred_claims`'s grind: the points, `absorb` anywhere in the frame, `first_nonce`

What the grind's points keep (`GB`: what every cut keeps, the frame words with `vars` at 160, `sums`' vector), through
writes below the saves off the words (`gb_keep`, `gb_call`). A transcript at frame offset `o` (`FsAtO`) and `absorb`
on it (`ab_preO`, `ab_fsO`, `ab_frO`). `first_nonce`'s precondition on the clone at 744 (`fn_pre`), its masks
from the loaded image (`img_keep`, `img_lo`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakF (tbl rcL)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-! ## The grind's points -/

/-- **The grind's points**: what every cut keeps, the frame words with `vars` at 160, `sums`' vector. -/
structure GB (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m)
  hp : Heap K m st.data.dmem [sv m] []
  sm : SumsAt m st.data.dmem

/-- Writes below the saves off the frame words (`G + 32` to `G + 176`). -/
def Off (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  Lo K m q ∧ (q.toNat < (R0 m).toNat + 40 ∨ (R0 m).toNat + 184 ≤ q.toNat)

/-- **The grind's points, through writes below the saves** that miss the frame words. -/
theorem gb_keep (hpre : Pre K Kc m) {st : MachineState} (hC : GB K m st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X) (hX : ∀ q, X q → Off K m q)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) : GB K m ⟨d', pc⟩ := by
  obtain ⟨-, -, -, -, hg, hs, hr, -⟩ := geo hpre
  have := w_le hpre
  have hX3 : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := (hX q h).1; exact ⟨this.1, by have := this.2; omega⟩
  exact ⟨body_lo hpre hC.bd hf (fun q h => (hX q h).1) hk hdf hsp,
    ws_keep hpre hC.ws hf (a := 32) (b := 176) (fun q h => by have := (hX q h).2; omega) (by simp [wsT]),
    heap_lo hpre hC.hp hf hX3 (fun v hv i hi hx => by
      rw [List.mem_singleton] at hv; subst hv; exact sv_win hpre (hX3 _ hx) i hi rfl) hk,
    sums_lo hpre hC.sm hf fun q h => (hX q h).1⟩

/-- **The grind's points through a walk and a call.** -/
theorem gb_call (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hC : GB K m st) {X Y : BitVec 64 → Prop}
    (hf1 : SameOutside st.data.dmem st1.data.dmem X) (hf2 : SameOutside st1.data.dmem st2.data.dmem Y)
    (hX : ∀ q, X q ∨ Y q → Off K m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hsv : Saved st1.data st2.data)
    (hdf1 : st1.data.df = st.data.df) (hsp : rspOf st2.data = G m) : GB K m st2 :=
  gb_keep (pc := st2.pc) hpre hC (hf1.trans hf2) hX (hk1.trans hsv.2.1) (hsv.2.2.trans hdf1) hsp

/-- Below the saves, from bounds around region 0. -/
theorem off_nat (hpre : Pre K Kc m) {q : BitVec 64} (h1 : (R0 m).toNat ≤ q.toNat + 4000)
    (h2 : q.toNat < (R0 m).toNat + 960) (h3 : q.toNat < (R0 m).toNat + 40 ∨ (R0 m).toNat + 184 ≤ q.toNat) :
    Off K m q := ⟨lo_nat hpre h1 h2, h3⟩

/-- A walk's frame in region 0 off the frame words. -/
theorem lim_off (hpre : Pre K Kc m) {lim : List (Nat × Nat × Nat)} {q : BitVec 64} (h : InLim m lim q)
    (hl : lim.all (fun p => decide (p.2.2 ≤ 960 ∧ (p.2.2 ≤ 40 ∨ 184 ≤ p.2.1))) = true) : Off K m q := by
  obtain ⟨p, hp, a, b⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  exact off_nat hpre (by omega) (by omega) (by omega)

/-- The window holds the stack below the saves. -/
theorem lo_win (hpre : Pre K Kc m) {q : BitVec 64} (h : Lo K m q) : InRange (W K m) (stack + K + 8) q := by
  obtain ⟨h1, -, h3, hw, -, hs, -, -⟩ := geo hpre
  obtain ⟨a, b⟩ := h
  rw [inRange_iff (by omega)]
  omega

/-! ## A transcript anywhere in the frame -/

/-- The transcript's state at frame offset `o`, its held challenge's word zero. -/
def FsAtO (m : MachineData) (d : DataMem) (o : Nat) (f : Fs) : Prop := fsOf d (fa m o) = f ∧ word d (fa m o) = 0

/-- **`absorb` on the transcript at `o`.** -/
theorem ab_preO (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m) {o : Nat}
    (ho : o + 232 ≤ 1000) (hdi : reg d .rdi = fa m o) {f : Fs} (hf : FsAtO m d.dmem o f) (hp : f.pend.toNat ≤ 4) :
    FsAbsorb.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 232) ho
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 336) (by decide)
  have mR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have hS : FsAbsorb.selfOf d = fa m o := hdi
  have hF : FsAbsorb.F d = rspOf d - BitVec.ofNat 64 336 := rfl
  have e8 : (rspOf d - BitVec.ofNat 64 336).toNat + 344 ≤ (rspOf m).toNat + 8 := by rw [b0]; omega
  have hn : FsAbsorb.nOf d = f.pend.toNat := by unfold FsAbsorb.nOf; rw [hS, ← hf.1]; rfl
  refine ⟨by rw [hS]; exact hf.2, by rw [hn]; omega, ?_, ?_, by rw [hsp]; omega, ?_, ?_, ?_, h.rcAt hpre,
    ro_nw hpre mR, ?_, ?_⟩ <;> (try rw [hS]) <;> (try rw [hF])
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · exact (win_part hpre h.win b1 e8).1
  · exact (win_part hpre h.win b1 e8).2
  · unfold Apart; omega
  · exact ro_apart hpre mR (by simp) f1 f2
  · exact ro_apart hpre mR (by simp) b1 e8

/-- **`absorb`'s frame** on the transcript at `o`. -/
theorem ab_frO (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m) {o : Nat} (ho : o + 232 ≤ 1000)
    (hdi : reg d .rdi = fa m o) {q : BitVec 64}
    (h : InRange (FsAbsorb.selfOf d + BitVec.ofNat 64 24) 208 q ∨ InRange (FsAbsorb.F d) 336 q) :
    ((R0 m).toNat + 32 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 240 + o) ∨
      ((R0 m).toNat - 336 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, -, f2⟩ := fa_win hpre (o := o) (n := 232) ho
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hF : (FsAbsorb.F d).toNat = (R0 m).toNat - 336 := (below_r0 hpre hsp (by decide)).1
  have hS : FsAbsorb.selfOf d = fa m o := hdi
  rcases h with h | h
  · rw [hS, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    exact .inl ⟨by omega, by omega⟩
  · rw [inRange_iff (by omega), hF] at h
    exact .inr ⟨by omega, by omega⟩

/-- **`absorb`'s step on the transcript at `o`.** -/
theorem ab_fsO (hpre : Pre K Kc m) {d d' : MachineData} (hsp : rspOf d = R0 m) {o : Nat} (ho : o + 232 ≤ 1000)
    (hdi : reg d .rdi = fa m o) (hP : FsAbsorb.Pre d) (hq : FsAbsorb.Post d d') {f : Fs} (hf : FsAtO m d.dmem o f) :
    FsAtO m d'.dmem o (ADModel.fsAbsorb f (reg d .rsi) (reg d .rdx) (reg d .rcx)) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 232) ho
  have hS : FsAbsorb.selfOf d = fa m o := hdi
  have h1 := ADAbsorb.absorb_fs hP hq
  rw [hS, hf.1] at h1
  refine ⟨h1, (keepW hq.2.2.1 (by omega) fun q hx => ?_).trans hf.2⟩
  have := ab_frO hpre hsp ho hdi hx
  rw [f0] at *
  omega

/-! ## `first_nonce` -/

omit [XHostV] [AllocModel] in
theorem m0_size : ((X86.Code.image.find m0L).map fun p => usizes p.1) = some 32 := by decide +kernel
omit [XHostV] [AllocModel] in
theorem m1_size : ((X86.Code.image.find m1L).map fun p => usizes p.1) = some 32 := by decide +kernel

/-- **An item of the loaded image at a cut**, as at the entry. -/
theorem img_keep (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {l : Label} {n : Nat}
    (hs : ((X86.Code.image.find l).map fun p => usizes p.1) = some n) (hn : n < 2 ^ 64) {bs : List UInt8}
    (hb : BytesAt m.dmem (Labels.label l).toBitVec bs) (hl : bs.length ≤ n) :
    BytesAt st.data.dmem (Labels.label l).toBitVec bs := fun i hi => by
  rw [hB.fr _ fun h => h.elim (hpre.imgSep _ (ADEqT.imgByte_of hs hn (by omega))) fun h => by
    rw [hb i hi] at h; cases h]
  exact hb i hi

/-- **An item of the loaded image, through writes below the saves.** -/
theorem img_lo (hpre : Pre K Kc m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → Lo K m q) {l : Label} {n : Nat}
    (hs : ((X86.Code.image.find l).map fun p => usizes p.1) = some n)
    (hn : n < 2 ^ 64) {bs : List UInt8} (hb : BytesAt d (Labels.label l).toBitVec bs) (hl : bs.length ≤ n) :
    BytesAt d' (Labels.label l).toBitVec bs := fun i hi => by
  rw [hf _ fun hx => hpre.imgSep _ (ADEqT.imgByte_of hs hn (by omega))
    ⟨(W K m, stack + K + 8), by simp [wrL], lo_win hpre (hX _ hx)⟩]
  exact hb i hi

/-- `first_nonce`'s masks at a cut. -/
theorem masks_body (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) :
    BytesAt st.data.dmem (tbl m0L) (maskBytes 1) ∧ BytesAt st.data.dmem (tbl m1L) (maskBytes 7) :=
  ⟨img_keep hpre hB m0_size (by decide) (ImageFacts.permute_masks hpre.img).1 (by decide),
    img_keep hpre hB m1_size (by decide) (ImageFacts.permute_masks hpre.img).2 (by decide)⟩

/-- `first_nonce`'s masks through writes below the saves. -/
theorem masks_lo (hpre : Pre K Kc m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → Lo K m q)
    (h : BytesAt d (tbl m0L) (maskBytes 1) ∧ BytesAt d (tbl m1L) (maskBytes 7)) :
    BytesAt d' (tbl m0L) (maskBytes 1) ∧ BytesAt d' (tbl m1L) (maskBytes 7) :=
  ⟨img_lo hpre hf hX m0_size (by decide) h.1 (by decide), img_lo hpre hf hX m1_size (by decide) h.2 (by decide)⟩

/-- **`first_nonce` on the clone's lanes at 744**, lane `a`. -/
theorem fn_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m)
    (hdi : reg d .rdi = fa m 744) {a : Nat} (ha : a < 25) (hsi : reg d .rsi = BitVec.ofNat 64 a)
    (hmk : BytesAt d.dmem (tbl m0L) (maskBytes 1) ∧ BytesAt d.dmem (tbl m1L) (maskBytes 7)) :
    FirstNonce.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, -, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 744) (n := 200) (by decide)
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 2832) (by decide)
  have mR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have hT : FirstNonce.TOf d = rspOf d - BitVec.ofNat 64 2832 := rfl
  have hD : FirstNonce.tplOf d = fa m 744 := hdi
  have e8 : (rspOf d - BitVec.ofNat 64 2832).toNat + 2840 ≤ (rspOf m).toNat + 8 := by rw [b0]; omega
  have hWn := hpre.stk.wNw
  have hA0 := ADEqT.apart_img m0_size (by decide) (by decide) hpre.imgSep (r := (W K m, stack + K + 8))
    (by simp [wrL]) hWn (by omega)
  have hA1 := ADEqT.apart_img m1_size (by decide) (by decide) hpre.imgSep (r := (W K m, stack + K + 8))
    (by simp [wrL]) hWn (by omega)
  have hR := ro_apart hpre mR (by simp) b1 e8
  obtain ⟨n0, n1, a0, a1, r0, r1, m01⟩ := hpre.msk
  dsimp only at hA0 hA1 hR
  unfold Apart at hA0 hA1 hR
  unfold NoWrap at hWn
  refine ⟨?_, ?_, ?_, by rw [hsp]; omega, ?_, ?_, h.df, ?_, h.rcAt hpre, ro_nw hpre mR, hmk.1, n0, a0, hmk.2, n1,
    a1, ?_, ?_, ?_, r0, r1, m01⟩ <;> simp -failIfUnchanged only [hT, hD]
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · unfold FirstNonce.atOf
    rw [show d.regs.get64 .rsi = _ from hsi, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  · exact (win_part hpre h.win b1 e8).1
  · exact (win_part hpre h.win b1 e8).2
  · unfold Apart; omega
  · unfold Apart; omega
  · show Apart _ 2840 (Labels.label m0L).toBitVec 32
    unfold Apart; omega
  · show Apart _ 2840 (Labels.label m1L).toBitVec 32
    unfold Apart; omega

/-- **`first_nonce`'s frame**: the stack below the call. -/
theorem fn_fr (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m) {q : BitVec 64}
    (h : InRange (FirstNonce.TOf d) 2832 q) : (R0 m).toNat - 2832 ≤ q.toNat ∧ q.toNat < (R0 m).toNat := by
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 2832) (by decide)
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  have hT : FirstNonce.TOf d = rspOf d - BitVec.ofNat 64 2832 := rfl
  rw [hT, inRange_iff (by omega), b0] at h
  omega

end

end

end X86.Pilot.ADGrind
