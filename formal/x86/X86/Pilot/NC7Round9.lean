module

public import X86.Pilot.NC7Round8
public import X86.Pilot.Memcpy

/-!
# `New_call_7`: `memcpy` from the frame, and the round's end at 518

`mcpy_call`: a call of `memcpy(dst, src, n)` from the frame (RSP at `G`), the frame's words kept, the copy's bytes
after. `l518`: not `keep`, on to 533 (`M533`); `keep`, `u` copied to the output's segment `r - 1`, the latch.
-/

namespace X86.Pilot.NC7Round9

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps18 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Leaves
  X86.Pilot.NC7Round1 X86.Pilot.NC7Round2 X86.Pilot.NC7Round5 X86.Pilot.NC7Round8

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
/-- A sub-range of a range apart from another. -/
theorem apart_sub {p q : BitVec 64} {n k o len : Nat} (h : Apart p n q k) (hnw : NoWrap p n) (hle : o + len ≤ n)
    (hl : 0 < len) : Apart (p + BitVec.ofNat 64 o) len q k := by
  unfold Apart at h ⊢
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A block allocated since the entry is apart from `memcpy`'s red zone at a call from the frame. -/
theorem blk_zone {m : MachineData} (hP : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    (hn : 0 < n) : Apart p n (G m - BitVec.ofNat 64 40) 48 := by
  obtain ⟨e, hG, -⟩ := nums hP
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have ha := blk_apart hP hb hn
  unfold Apart at ha ⊢
  rw [toNat_below (by omega)]
  omega

/-- A frame byte is not in a block allocated since the entry. -/
theorem blk_frame {m : MachineData} (hP : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    (hn : 0 < n) {a : Nat} (ha : a < 41720) : ¬InRange p n (G m + BitVec.ofNat 64 a) := by
  obtain ⟨e, hG, -⟩ := nums hP
  have hA := blk_apart hP hb hn
  have hnw := hb.nw
  unfold Apart at hA
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A block's word through a change at frame and window bytes or in a range apart from the block. -/
theorem blk_keep {m : MachineData} (hP : Pre m) {d d' : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    {a : BitVec 64} {len : Nat} (hpa : Apart p n a len) (hna : NoWrap a len) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (WB m) (WIN + 41712) q ∨ InRange a len q) {j : Nat}
    (hj : 8 * j + 8 ≤ n) : word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j)) :=
  hf.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases hX _ h with h | h
    · exact blk_out hP hb (i := 8 * j + i) (by omega) (.inl h)
    · exact not_inRange_of_apart hpa hb.nw hna (by omega) h

/-- A frame word from offset 8 through a change at the frame's first word, a block or the red zone. -/
theorem fw_cpy {m : MachineData} (hP : Pre m) {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d0 p n)
    (hn : 0 < n) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (G m + BitVec.ofNat 64 0) 8 q ∨ InRange p n q ∨
      InRange (G m - BitVec.ofNat 64 40) 40 q) {o : Nat} (h8 : 8 ≤ o) (ho : o + 8 ≤ 41720) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases hX _ h with h | h | h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact blk_frame hP hb hn (by omega) h
    · exact below_notIn' hP (by decide) (by omega) h

/-- **`memcpy(dst, src, n)`** from the frame: the copy's bytes, the frame's words and the callee-saved registers
kept, every other byte as it was but the red zone. -/
theorem mcpy_call {k i : Nat} {m : MachineData} (hpre : PreR m)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {E : Env} {st : MachineState}
    {ws : List (Nat × BitVec 64)} (hws : InFrame ws) (hcf : CallFrame m (G m) ws st.data)
    (hpc : Stop.Ok E k st (.call "memcpy" i)) (hsp : rspOf st.data = G m) {dst src : BitVec 64} {n : Nat}
    (hdi : reg st.data .rdi = dst) (hsi : reg st.data .rsi = src) (hdx : reg st.data .rdx = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hdM : Mapped st.data.dmem dst n) (hdN : NoWrap dst n) (hsM : Mapped st.data.dmem src n)
    (hsN : NoWrap src n) (hds : Apart dst n src n) (hdz : Apart dst n (G m - BitVec.ofNat 64 40) 48)
    (hsz : Apart src n (G m - BitVec.ofNat 64 40) 48)
    (hdw : ∀ p ∈ ws, ∀ j < 8, ¬InRange dst n (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange dst n q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q) →
      Kept st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      bytesOf st'.data.dmem dst n = bytesOf st.data.dmem src n → Eventually stepX R st') :
    Eventually stepX R st := by
  have hP := hpre.toPre
  obtain ⟨e, hG, hr⟩ := nums hP
  have hal := hpre.al
  obtain ⟨hmZ, hnZ⟩ := zone_ok hP hcf.kept
  have hd1 : Memcpy.dst st.data = dst := hdi
  have hs1 : Memcpy.src st.data = src := hsi
  have hn1 : Memcpy.len st.data = n := by
    unfold Memcpy.len
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hz1 : Memcpy.zone st.data = G m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hsp]
  have hpreM : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact hdM
    · exact hdN
    · exact hsM
    · exact hsN
    · exact hds
    · exact hmZ
    · exact hnZ
    · exact hdz
    · exact hsz
    · rw [hsp]
      have : (rspOf m).toNat = (G m).toNat + 41712 := hr.symm
      omega
    · exact hcf.df.trans hP.df
  refine CallFrame.step (env := E) hcf hpc hmc hpreM
    (X := fun q => InRange (Memcpy.dst st.data) (Memcpy.len st.data) q ∨ InRange (Memcpy.zone st.data) 40 q)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs => ?_
  · intro p hp j hj h
    rw [hd1, hn1, hz1] at h
    rcases h with h | h
    · exact hdw p hp j hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact below_notIn' hP (by decide) (by have := hws p hp; omega) h
  have hfc := hq.2.2.1
  have hsv := hq.2.2.2
  have hbytes := hq.1
  rw [hd1, hn1, hz1] at hfc
  rw [hd1, hn1, hs1] at hbytes
  exact cont st2 hpc2 (by rw [hsp2, hsp]) hcf2 hfc hsv.2.1 hcs hbytes

end

end X86.Pilot.NC7Round9
