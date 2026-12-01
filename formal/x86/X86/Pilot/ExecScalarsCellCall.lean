module

public import X86.Pilot.ExecScalarsMemAt
public import X86.Pilot.ExecScalarsFetchEnv
public import X86.Pilot.ExecScalarsReadBytes

/-!
# `cpu::execute::execute_scalars`: `Mem::cell` called from the loop

`cell_call`: at a call leaf whose memory differs from a cut's in scratch bytes only, with the output at frame offset
64 and the pages' pointer and length from the `Mem`'s header (frame words 280, 288), `MemCell.Pre` holds; after the
call the output is the decoded `Mem`'s cell (`memOf`'s `cell`: in its page, or `Cell::UNWRITTEN`, the zero bytes at
`MemCell.lab`), and the change is still scratch. `cellOf_shift`: a cell read from equal bytes elsewhere.
-/

namespace X86.Pilot.ExecScalarsCellCall

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt

@[expose] public section

/-- `Mem::cell`. -/
def cellL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem4cell"

/-- Equal words, both data memory, have equal bytes. -/
theorem bytes_eq {d d' : DataMem} {a a' : BitVec 64} (hm : Mapped d a 8) (hm' : Mapped d' a' 8)
    (h : word d' a' = word d a) {i : Nat} (hi : i < 8) :
    d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  have e1 := byteOf_word hm rfl hi
  have e2 := byteOf_word hm' h hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (hm' i hi)
  rw [hy] at e1 ⊢
  rw [hy'] at e2 ⊢
  simp only [Option.getD_some] at e1 e2
  rw [e1, e2]

/-- **A cell read from equal bytes** elsewhere. -/
theorem cellOf_shift {d d' : DataMem} {a a' : BitVec 64} (hm : Mapped d a 24)
    (h : ∀ i < 24, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    cellOf d' a' = cellOf d a := by
  let f : Nat → UInt8 := fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0
  have g : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some (f i) := fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
    simp only [f, hy, Option.getD_some]
  have L : ∀ o n, o + n ≤ 24 → Mem.loadInt d' (at' a' o) n = Mem.loadInt d (at' a o) n := fun o n hn => by
    have g1 : ∀ i < n, d'.get? (at' a' o + BitVec.ofNat 64 i) = some (f (o + i)) := fun i hi => by
      unfold at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega)]
      exact g _ (by omega)
    have g2 : ∀ i < n, d.get? (at' a o + BitVec.ofNat 64 i) = some (f (o + i)) := fun i hi => by
      unfold at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact g _ (by omega)
    rw [loadInt_of_get? _ _ n _ g1, loadInt_of_get? _ _ n _ g2]
  have L0 := L 0 8 (by decide)
  rw [at0, at0] at L0
  unfold cellOf u32 word wordN
  rw [L0, L 8 8 (by decide), L 16 4 (by decide), L 20 1 (by decide)]

variable [AllocModel] [XHostV]

/-- **`Mem::cell` called from the loop**: its precondition at the call leaf `d1`, and after it the output at frame
offset 64 is the decoded `Mem`'s cell `c`, the change from the cut scratch. -/
theorem cell_call {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st) (hj : JtOk m)
    {d1 : MachineData} (hf : SameOutside st.data.dmem d1.dmem (Scr m)) (hk : Kept st.data.dmem d1.dmem)
    (hrsp : rspOf d1 = F8 m) (hdi : reg d1 .rdi = at' (Fr m) 64)
    (hsi : reg d1 .rsi = word st.data.dmem (at' (Fr m) 280)) (hdx : reg d1 .rdx = word st.data.dmem (at' (Fr m) 288))
    {c : Nat} (hc : c < 2 ^ 32) (hcx : reg d1 .rcx = BitVec.ofNat 64 c) :
    MemCell.Pre d1 ∧ ∀ d2, MemCell.Post d1 d2 →
      cellOf d2.dmem (at' (Fr m) 64) = (memOf st.data.dmem (at' (Fr m) 272)).cell c ∧
      SameOutside st.data.dmem d2.dmem (Scr m) ∧ Kept st.data.dmem d2.dmem := by
  have hs := bd.stk
  have hr := bd.rep
  have P := hr.pages
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have eF := fr_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hW := (win_facts hs).1
  unfold NoWrap nWn at hW
  have e64 : (at' (Fr m) 64).toNat = (Fr m).toNat + 64 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  -- a block apart from the window: its bytes kept, apart from the output and the return slot
  have out : ∀ {b : BitVec 64} {n : Nat}, Apart b n (Wn m) nWn → NoWrap b n → ∀ i < n,
      d1.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i) := fun ha hn i hi =>
    hf _ fun hq => not_inRange_of_apart ha hn (win_facts hs).1 hi (scr_win hs hq)
  have apO : ∀ {b : BitVec 64} {n : Nat}, Apart b n (Wn m) nWn → Apart b n (at' (Fr m) 64) 24 := fun ha => by
    unfold Apart nWn at *
    rw [e64]
    omega
  have apK : ∀ {b : BitVec 64} {n : Nat}, Apart b n (Wn m) nWn → Apart b n (F8 m) 8 := fun ha => by
    unfold Apart nWn at *
    rw [e1]
    omega
  have hF8 := f8_map hs bd
  have hO : Mapped st.data.dmem (at' (Fr m) 64) 24 := ((fr_map hs).1.of_kept bd.cf.kept).shift (by decide)
  have hseg : MemCell.segOf d1 = c / 65536 := by
    unfold MemCell.segOf
    rw [show d1.regs.get64 .rcx = BitVec.ofNat 64 c from hcx, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt hc]
  have hoff : MemCell.offOf d1 = c % 65536 := by
    unfold MemCell.offOf
    rw [show d1.regs.get64 .rcx = BitVec.ofNat 64 c from hcx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  have hlen : (d1.regs.get64 .rdx).toNat = lenAt st.data.dmem (at' (Fr m) 272) := by
    rw [show d1.regs.get64 .rdx = _ from hdx]
    show (word _ (at' (Fr m) 288)).toNat = (word _ (at' (at' (Fr m) 272) 16)).toNat
    rw [at_add]
  have hpage : MemCell.pageOf d1 = ptrAt st.data.dmem (at' (Fr m) 272) + BitVec.ofNat 64 (24 * (c / 65536)) := by
    unfold MemCell.pageOf
    rw [show d1.regs.get64 .rsi = _ from hsi, hseg]
    show word _ (at' (Fr m) 280) + _ = word _ (at' (at' (Fr m) 272) 8) + _
    rw [at_add]
  have hkM : Mapped d1.dmem (F8 m) 8 := (hF8.1.mono (by decide)).of_kept hk
  have hkN : NoWrap (F8 m) 8 := hF8.2.mono (by decide)
  have hoM : Mapped d1.dmem (at' (Fr m) 64) 24 := hO.of_kept hk
  have hoN : NoWrap (at' (Fr m) 64) 24 := by unfold NoWrap; rw [e64]; omega
  have hok : Apart (at' (Fr m) 64) 24 (rspOf d1) 8 := by unfold Apart; rw [hrsp, e64, e1]; omega
  by_cases hl : c / 65536 < lenAt st.data.dmem (at' (Fr m) 272)
  · -- in a page
    have hcap : capAt st.data.dmem (at' (Fr m) 272) ≠ 0 := by have := P.vec.le; omega
    obtain ⟨-, -, aM, aN, -, -⟩ := P.vec.own hcap
    have hle := P.vec.le
    have aW : Apart (ptrAt st.data.dmem (at' (Fr m) 272)) (capAt st.data.dmem (at' (Fr m) 272) * 24) (Wn m) nWn := by
      have h := hr.win _ (mem_M GR st.data.dmem (Fr m) (ctx m).nops (b := vblk st.data.dmem (at' (Fr m) 272) 24)
        (by simp)) (by unfold vblk blkAt; simp only [hcap, ↓reduceIte]; omega)
      unfold vblk blkAt at h
      simpa only [hcap, ↓reduceIte] using h
    obtain ⟨-, -, gM, gN, -, -, -⟩ := P.own _ hl
    have gW : Apart (pptr st.data.dmem (at' (Fr m) 272) (c / 65536)) 1572864 (Wn m) nWn :=
      hr.win _ (mem_page GR st.data.dmem (Fr m) (ctx m).nops hl) (by simp)
    have hdesc := P.desc _ hl
    -- the descriptor's words at `d1`
    have dw : ∀ o, o + 8 ≤ 24 → word d1.dmem (MemCell.pageOf d1 + BitVec.ofNat 64 o) =
        word st.data.dmem (ptrAt st.data.dmem (at' (Fr m) 272) + BitVec.ofNat 64 (24 * (c / 65536) + o)) := by
      intro o ho
      rw [hpage, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact out aW aN _ (by omega)
    have hsrc : MemCell.srcOf d1 = cellAddr st.data.dmem (at' (Fr m) 272) c := by
      unfold MemCell.srcOf
      rw [hseg, hlen]
      simp only [hl, ↓reduceIte]
      rw [dw 8 (by decide), hoff]
      rfl
    have sM : Mapped st.data.dmem (cellAddr st.data.dmem (at' (Fr m) 272) c) 24 :=
      gM.shift (o := 24 * (c % 65536)) (by omega)
    have sN : NoWrap (cellAddr st.data.dmem (at' (Fr m) 272) c) 24 := gN.shift (by omega) (by decide)
    have sW : Apart (cellAddr st.data.dmem (at' (Fr m) 272) c) 24 (Wn m) nWn := by
      unfold NoWrap at gN
      unfold Apart nWn at gW ⊢
      unfold cellAddr
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    have pM : Mapped st.data.dmem (MemCell.pageOf d1) 24 := by
      rw [hpage]
      exact aM.shift (by omega)
    have pN : NoWrap (MemCell.pageOf d1) 24 := by rw [hpage]; exact aN.shift (by omega) (by decide)
    have pW : Apart (MemCell.pageOf d1) 24 (Wn m) nWn := by
      rw [hpage]
      unfold NoWrap at aN
      unfold Apart nWn at aW ⊢
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    refine ⟨⟨by rw [hrsp]; exact hkM, by rw [hrsp]; exact hkN, by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoM,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoN, hj.lab32, fun _ => ⟨pM.of_kept hk, pN,
      by rw [hrsp]; exact apK pW, ?_⟩, by rw [hsrc]; exact sM.of_kept hk, by rw [hsrc]; exact sN,
      by rw [hsrc, show d1.regs.get64 .rdi = _ from hdi]; exact apO sW, by rw [hsrc, hrsp]; exact apK sW,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hok⟩, fun d2 hq => ?_⟩
    · rw [hoff, dw 16 (by decide), hdesc.2]
      show c % 65536 < (BitVec.ofNat 64 65536).toNat
      rw [BitVec.toNat_ofNat]
      omega
    obtain ⟨hw, hf2, -, hk2, -⟩ := hq
    refine ⟨?_, fun q hq => (hf2 q fun h => hq ?_).trans (hf q hq), hk.trans hk2⟩
    · rw [show d1.regs.get64 .rdi = _ from hdi, hsrc] at hw
      have hm2 : Mapped d2.dmem (at' (Fr m) 64) 24 := hoM.of_kept hk2
      have h24 : ∀ i < 24, d2.dmem.get? (at' (Fr m) 64 + BitVec.ofNat 64 i) =
          d1.dmem.get? (cellAddr st.data.dmem (at' (Fr m) 272) c + BitVec.ofNat 64 i) := fun i hi => by
        have ht := hw (i / 8) (by omega)
        have hb := bytes_eq ((sM.of_kept hk).shift (o := 8 * (i / 8)) (n' := 8) (by omega))
          (hm2.shift (o := 8 * (i / 8)) (n' := 8) (by omega)) ht (i := i % 8) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 * (i / 8) + i % 8 = i by omega] at hb
      rw [cellOf_shift (sM.of_kept hk) h24, cellOf_shift sM fun i hi => out sW sN i hi]
      show _ = if c / 65536 < lenAt st.data.dmem (at' (Fr m) 272) then _ else _
      simp only [hl, ↓reduceIte]
    · rw [show d1.regs.get64 .rdi = _ from hdi] at h
      rw [X86.Sym.inRange_iff (by rw [e64]; omega), e64] at h
      refine .inl ⟨(48, 224), by simp [scrR], ?_⟩
      show InRange (Fr m + BitVec.ofNat 64 48) 224 q
      rw [inRange_add_iff (by omega_only [hF])]
      omega_only [h]
  · -- past the pages: the unwritten cell
    have lM := X86.Pilot.F64Inv.mapped_of_bytes hj.lab
    simp only [List.length_replicate] at lM
    have lN : NoWrap MemCell.lab 24 := by unfold NoWrap; have := hj.lab32; omega
    have lA := ExecScalarsFetch.agree_m bd lM lN hj.labW hj.labG
    have hsrc : MemCell.srcOf d1 = MemCell.lab := by
      unfold MemCell.srcOf
      rw [hseg, hlen]
      simp only [hl, ↓reduceIte]
    have lM' : Mapped st.data.dmem MemCell.lab 24 := fun i hi => by rw [lA i hi]; exact lM i hi
    refine ⟨⟨by rw [hrsp]; exact hkM, by rw [hrsp]; exact hkN, by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoM,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoN, hj.lab32, fun h => absurd (by rwa [hseg, hlen] at h) hl,
      by rw [hsrc]; exact lM'.of_kept hk, by rw [hsrc]; exact lN,
      by rw [hsrc, show d1.regs.get64 .rdi = _ from hdi]; exact apO hj.labW, by rw [hsrc, hrsp]; exact apK hj.labW,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hok⟩, fun d2 hq => ?_⟩
    obtain ⟨hw, hf2, -, hk2, -⟩ := hq
    refine ⟨?_, fun q hq => (hf2 q fun h => hq ?_).trans (hf q hq), hk.trans hk2⟩
    · rw [show d1.regs.get64 .rdi = _ from hdi, hsrc] at hw
      have hm2 : Mapped d2.dmem (at' (Fr m) 64) 24 := hoM.of_kept hk2
      have h24 : ∀ i < 24, d2.dmem.get? (at' (Fr m) 64 + BitVec.ofNat 64 i) =
          d1.dmem.get? (MemCell.lab + BitVec.ofNat 64 i) := fun i hi => by
        have ht := hw (i / 8) (by omega)
        have hb := bytes_eq ((lM'.of_kept hk).shift (o := 8 * (i / 8)) (n' := 8) (by omega))
          (hm2.shift (o := 8 * (i / 8)) (n' := 8) (by omega)) ht (i := i % 8) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 * (i / 8) + i % 8 = i by omega] at hb
      have hz : ∀ i < 24, d1.dmem.get? (MemCell.lab + BitVec.ofNat 64 i) = some 0 := fun i hi => by
        rw [out hj.labW lN i hi, lA i hi, hj.lab i (by simp [hi]), List.getElem_replicate]
      rw [cellOf_shift (lM'.of_kept hk) h24, ExecScalarsRead.cellOf_zero hz]
      show _ = if c / 65536 < lenAt st.data.dmem (at' (Fr m) 272) then _ else _
      simp only [hl, ↓reduceIte]
    · rw [show d1.regs.get64 .rdi = _ from hdi] at h
      rw [X86.Sym.inRange_iff (by rw [e64]; omega), e64] at h
      refine .inl ⟨(48, 224), by simp [scrR], ?_⟩
      show InRange (Fr m + BitVec.ofNat 64 48) 224 q
      rw [inRange_add_iff (by omega_only [hF])]
      omega_only [h]

end

end X86.Pilot.ExecScalarsCellCall
