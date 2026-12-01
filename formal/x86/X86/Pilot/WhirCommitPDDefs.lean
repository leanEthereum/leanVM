module

public import X86.Pilot.WhirCommitPCKit
public import X86.Pilot.WhirCommitPCFrame

/-!
# `stable_pcs::whir::commit_words`: the cuts after `encode`'s division

`PDOk` (`D206` to the return) through a first cut, back from `written`'s dispatch (`A272`, directive 272): the
codeword's items written (`cw0`), its block at R15 (`items` of 4096 words), RBX its length, RBP and R12 the items.
On the way, `P256`: back from the items' `__rust_alloc`, the captures of `fill` and of its lane closure stored in
the frame (`WCaps`). From `D206` on, the rows' `Vec` is the transform's at `G + 112` (`MFix`), as `encode`'s
closure overwrites `G + 16`. `pdOk_of`: `PDOk` from the step to `A272` (`WOk`) and the rest (`RestAOk`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- The codeword's items of 4096 words. -/
def Args.items (a : Args) : Nat := (a.cwLen + 4095) / 4096

section
variable [XHostV] [AllocModel]

/-- **What every cut past the division keeps**: `NFix` with the rows' `Vec` the transform's (capacity, pointer,
length, `dim` at `G + 112`), every row written. -/
structure MFix (m : MachineData) (d : DataMem) : Prop where
  hs : StAt m d 864 (argsOf m).hst
  rb : fw m d 1064 = BitVec.ofNat 64 (8 * (argsOf m).rw)
  im : fw m d 1072 = BitVec.ofNat 64 (argsOf m).img
  lb : Blk m.dmem d (fw m d 176) (32 * 2 ^ (argsOf m).ld)
  lz : ∀ t < 2 ^ (argsOf m).ld, ∀ j < 4, word d (fw m d 176 + BitVec.ofNat 64 (32 * t + 8 * j)) = 0
  ln : fw m d 184 = BitVec.ofNat 64 (2 ^ (argsOf m).ld)
  ld : fw m d 64 = BitVec.ofNat 64 (argsOf m).ld
  lw : fw m d 272 = reg m .r8
  ha : fw m d 288 = G m + BitVec.ofNat 64 864
  rc : nRows (argsOf m).ld ≤ (fw m d 112).toNat
  cb : 8 * (fw m d 112).toNat < 2 ^ 63
  rl : fw m d 128 = BitVec.ofNat 64 (nRows (argsOf m).ld)
  dm : fw m d 136 = BitVec.ofNat 64 (argsOf m).ld
  rbk : (fw m d 112).toNat ≠ 0 → Blk m.dmem d (fw m d 120) (8 * (fw m d 112).toNat)
  ap : (fw m d 112).toNat ≠ 0 → Apart (fw m d 120) (8 * (fw m d 112).toNat) (fw m d 176) (32 * 2 ^ (argsOf m).ld)
  rows : ∀ i < (argsOf m).ld, RowsAt (argsOf m).ld d (fw m d 120) i

end

/-- `MFix`'s frame words. -/
def mfO (o : Nat) : Prop :=
  o = 1064 ∨ o = 1072 ∨ o = 176 ∨ o = 184 ∨ o = 64 ∨ o = 272 ∨ o = 288 ∨ o = 112 ∨ o = 120 ∨ o = 128 ∨
    o = 136 ∨ (864 ≤ o ∧ o < 1064)

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **`MFix` through a change** off its frame words, the leaves and the rows' block, the data memory and the
registry kept. -/
theorem MFix.keep {m : MachineData} {d d' : DataMem} (h : MFix m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (hw : ∀ o, mfO o → ∀ j < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hb : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬X (fw m d 176 + BitVec.ofNat 64 i))
    (hr : (fw m d 112).toNat ≠ 0 → ∀ i < 8 * (fw m d 112).toNat, ¬X (fw m d 120 + BitVec.ofNat 64 i)) :
    MFix m d' := by
  have e : ∀ o, mfO o → fw m d' o = fw m d o := fun o ho => fw_keep hf (hw o ho)
  have hbk := h.lb
  have e176 := e 176 (by unfold mfO; omega)
  have e120 := e 120 (by unfold mfO; omega)
  have e112 := e 112 (by unfold mfO; omega)
  refine ⟨fun l hl => ?_, ?_, ?_, ?_, fun t ht j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h0 => ?_,
    fun h0 => ?_, fun i hi => ?_⟩
  · rw [e _ (by unfold mfO; omega)]; exact h.hs l hl
  · rw [e _ (by unfold mfO; omega)]; exact h.rb
  · rw [e _ (by unfold mfO; omega)]; exact h.im
  · rw [e176]
    have hm0 := hbk.map 0 (by have := Nat.two_pow_pos (argsOf m).ld; omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
    exact ⟨hbk.ne, hbk.nw, hbk.map.of_kept hk, hbk.rg, hbk.fresh, (hlv _ hm0).trans hbk.lv⟩
  · rw [e176, ← h.lz t ht j hj]
    refine hf.word fun i hi hx => hb (32 * t + 8 * j + i) ?_ ?_
    · have : 32 * t + 32 ≤ 32 * 2 ^ (argsOf m).ld := by omega
      omega
    · simpa only [add_ofNat_add] using hx
  · rw [e _ (by unfold mfO; omega)]; exact h.ln
  · rw [e _ (by unfold mfO; omega)]; exact h.ld
  · rw [e _ (by unfold mfO; omega)]; exact h.lw
  · rw [e _ (by unfold mfO; omega)]; exact h.ha
  · rw [e112]; exact h.rc
  · rw [e112]; exact h.cb
  · rw [e _ (by unfold mfO; omega)]; exact h.rl
  · rw [e _ (by unfold mfO; omega)]; exact h.dm
  · rw [e120, e112]
    have hr' := h.rbk (by rwa [e112] at h0)
    have hm0 := hr'.map 0 (by rw [e112] at h0; omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
    exact ⟨hr'.ne, hr'.nw, hr'.map.of_kept hk, hr'.rg, hr'.fresh, (hlv _ hm0).trans hr'.lv⟩
  · rw [e120, e176, e112]; exact h.ap (by rwa [e112] at h0)
  · rw [e120]
    intro j h1 h2
    rw [← h.rows i hi j h1 h2]
    have h0 : (fw m d 112).toNat ≠ 0 := by
      have := rowAt_succ (dim := (argsOf m).ld) (i := i) hi
      have := rowAt_mono (dim := (argsOf m).ld) (i := i + 1) (by omega)
      have := rowAt_dim (argsOf m).ld
      have := h.rc
      omega
    refine hf.word fun q hq hx => hr h0 (8 * (rowAt (argsOf m).ld i + (j - i - 1)) + q) ?_
      (by simpa only [add_ofNat_add] using hx)
    have := rowAt_succ (dim := (argsOf m).ld) (i := i) hi
    have := rowAt_mono (dim := (argsOf m).ld) (i := i + 1) (by omega)
    have := rowAt_dim (argsOf m).ld
    have := h.rc
    omega

/-- **`MFix` at the division.** -/
theorem mfix_of {SX k : Nat} {m : MachineData} {st : MachineState} (hD : D206 SX k m st) :
    MFix m st.data.dmem := by
  have hn := hD.nf
  obtain ⟨n112, n120, n128, n136⟩ := hD.nt
  refine ⟨hn.hs, hn.rb, hn.im, hn.lb, hn.lz, hn.ln, hn.ld, hn.lw, hn.ha, ?_, ?_, ?_, n136, ?_, ?_, ?_⟩
  · rw [n112]; exact hn.rc
  · rw [n112]; exact hn.cb
  · rw [n128]; exact hn.rl
  · rw [n112, n120]; exact hn.rbk
  · rw [n112, n120]; exact hn.ap
  · rw [n120]; exact hD.rows

/-! ## The codeword's sizes -/

/-- The codeword's sizes as numbers. -/
structure CwN (m : MachineData) : Prop where
  mr : (argsOf m).mr = 2 ^ ((argsOf m).ld - (argsOf m).lir)
  ml : (argsOf m).ml = (argsOf m).rw * (argsOf m).mr
  cl : (argsOf m).cwLen = (argsOf m).rw * 2 ^ (argsOf m).ld
  cb : 8 * (argsOf m).cwLen < 2 ^ 60
  c0 : 0 < (argsOf m).cwLen
  it : (argsOf m).cwLen ≤ 4096 * (argsOf m).items ∧ 4096 * (argsOf m).items < (argsOf m).cwLen + 4096
  ib : 32768 * (argsOf m).items < 2 ^ 61
  ld : (argsOf m).ld ≤ 56
  lir : (argsOf m).lir < 64

theorem cwN {SX : Nat} {m : MachineData} (hpre : Pre SX m) : CwN m := by
  have hml := hpre.ml
  have h0 := hpre.rw0
  have hl := hpre.lirl
  have hb := hpre.bnd
  have hrl := hpre.rwl
  have hld := (ld_le hpre).1
  have hmr : (argsOf m).mr = 2 ^ ((argsOf m).ld - (argsOf m).lir) := by
    unfold Args.mr; rw [hml, Nat.mul_div_cancel_left _ h0]
  have hcl : (argsOf m).cwLen = (argsOf m).rw * 2 ^ (argsOf m).ld := by
    unfold Args.cwLen; rw [hml, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hl]
  have hp : 1 ≤ 2 ^ (argsOf m).ld := Nat.one_le_two_pow
  have h1 : (argsOf m).rw * 2 ^ (argsOf m).ld ≤ (argsOf m).lw * 2 ^ (argsOf m).ld := Nat.mul_le_mul_right _ hrl
  have h2 : 64 * ((argsOf m).lw * 2 ^ (argsOf m).ld) < 2 ^ 63 := by rw [← Nat.mul_assoc]; exact hb
  have h3 : (argsOf m).rw ≤ (argsOf m).rw * 2 ^ (argsOf m).ld := Nat.le_mul_of_pos_right _ hp
  refine ⟨hmr, by rw [hmr, hml], hcl, by rw [hcl]; omega, by rw [hcl]; omega, ?_, ?_, hld, by omega⟩
  · unfold Args.items; omega
  · unfold Args.items; rw [hcl]; omega

/-! ## The captures and the cuts -/

/-- `fill`'s captures at `G + 336`, the lane closure's at `G + 840`, the values they point to. -/
structure WCaps (m : MachineData) (d : DataMem) : Prop where
  w200 : fw m d 200 = BitVec.ofNat 64 (argsOf m).rw
  w296 : fw m d 296 = BitVec.ofNat 64 (argsOf m).mr
  w328 : fw m d 328 = BitVec.ofNat 64 (argsOf m).stride
  w336 : fw m d 336 = G m + BitVec.ofNat 64 200
  w344 : fw m d 344 = G m + BitVec.ofNat 64 840
  w352 : fw m d 352 = msgP m
  w360 : fw m d 360 = BitVec.ofNat 64 (argsOf m).ml
  w368 : fw m d 368 = G m + BitVec.ofNat 64 296
  w376 : fw m d 376 = G m + BitVec.ofNat 64 328
  w840 : fw m d 840 = G m + BitVec.ofNat 64 7
  w848 : fw m d 848 = G m + BitVec.ofNat 64 200
  w856 : fw m d 856 = G m + BitVec.ofNat 64 296
  lmb : d.get? (G m + BitVec.ofNat 64 7) = m.dmem.get? (rspOf m + BitVec.ofNat 64 16)

/-- **Back from the items' `__rust_alloc`**: the captures stored, the block at RAX. -/
structure P256 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 256)
  fx : Fx SX m st.data
  mf : MFix m st.data.dmem
  cp : WCaps m st.data.dmem
  rsp : rspOf st.data = G m
  db : Blk m.dmem st.data.dmem (st.data.regs.get64 .rax) (32768 * (argsOf m).items)
  aL : Apart (st.data.regs.get64 .rax) (32768 * (argsOf m).items) (fw m st.data.dmem 176)
    (32 * 2 ^ (argsOf m).ld)
  aR : (fw m st.data.dmem 112).toNat ≠ 0 → Apart (st.data.regs.get64 .rax) (32768 * (argsOf m).items)
    (fw m st.data.dmem 120) (8 * (fw m st.data.dmem 112).toNat)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (argsOf m).cwLen
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).items
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 9223372036854775800

/-- **Back from `written`'s dispatch**: the codeword's words, its block at R15. -/
structure A272 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 272)
  fx : Fx SX m st.data
  mf : MFix m st.data.dmem
  rsp : rspOf st.data = G m
  nl : fw m st.data.dmem 200 = BitVec.ofNat 64 (argsOf m).rw
  db : Blk m.dmem st.data.dmem (st.data.regs.get64 .r15) (32768 * (argsOf m).items)
  aL : Apart (st.data.regs.get64 .r15) (32768 * (argsOf m).items) (fw m st.data.dmem 176)
    (32 * 2 ^ (argsOf m).ld)
  aR : (fw m st.data.dmem 112).toNat ≠ 0 → Apart (st.data.regs.get64 .r15) (32768 * (argsOf m).items)
    (fw m st.data.dmem 120) (8 * (fw m st.data.dmem 112).toNat)
  cw : ∀ w < (argsOf m).cwLen,
    word st.data.dmem (st.data.regs.get64 .r15 + BitVec.ofNat 64 (8 * w)) = (argsOf m).cw0 w
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (argsOf m).cwLen
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).items
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).items
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 9223372036854775800

def WOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, D206 SX k m st → Eventually stepX (A272 SX k m) st

def RestAOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, A272 SX k m st → Eventually stepX (Ret SX m) st

/-- **`PDOk` from the steps.** -/
theorem pdOk_of {SX k : Nat} (hw : WOk SX k) (hr : RestAOk SX k) : PDOk SX k :=
  fun m hpre st hD => (hw m hpre st hD).bind fun s1 h1 => hr m hpre s1 h1

end

end

end X86.Pilot.WhirCommit
