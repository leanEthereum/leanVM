module

public import X86.Pilot.NC7Round1
public import X86.Pilot.NC7Facts3
public import X86.Pilot.NC7Turns
public import X86.Pilot.Memset

/-!
# `New_call_7`: `memset` of a frame range, and what the round's steps share

`mset_call`: a call of `memset(G + o, 0, n)` from the frame (RSP at `G`), its range zero after, the frame's words
kept. The facts the round's steps share (`RB.next`, `TK.next`, the latches `val_ne`/`val_eq`).
-/

namespace X86.Pilot.NC7Round2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps17
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Facts3 X86.Pilot.NC7Round1

@[expose] public section

variable [XHostV] [AllocModel]

/-- The frame's bytes are not in the `n ≤ 96` bytes below it. -/
theorem below_notIn' {m : MachineData} (hpre : Pre m) {n o : Nat} (hn : n ≤ 96) (ho : o < 41720) :
    ¬InRange (G m - BitVec.ofNat 64 n) n (G m + BitVec.ofNat 64 o) := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 n).toNat = (G m).toNat - n := toNat_below (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The `n ≤ 96` bytes below the frame are in the windows. -/
theorem below_in' {m : MachineData} (hpre : Pre m) {n : Nat} (hn : n ≤ 96) {q : BitVec 64}
    (h : InRange (G m - BitVec.ofNat 64 n) n q) : InRange (WB m) (WIN + 41712) q := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 n).toNat = (G m).toNat - n := toNat_below (by omega)
  have hn' := hpre.fNw
  unfold NoWrap at hn'
  simp only [← Nat.add_assoc] at hn'
  have h2 : (WB m).toNat + (WIN + 41712) ≤ 2 ^ 64 := by rw [← Nat.add_assoc]; omega
  rw [inRange_iff (by rw [hb]; omega), hb] at h
  rw [inRange_iff h2, ← Nat.add_assoc]
  clear h2 hn'
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize q.toNat = c at *
  omega

/-- `memset`'s red zone and return address at a call from the frame (RSP at `G`). -/
theorem zone_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m - BitVec.ofNat 64 40) 48 ∧ NoWrap (G m - BitVec.ofNat 64 40) 48 := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 40).toNat = (G m).toNat - 40 := toNat_below (by omega)
  have hn' := hpre.fNw
  unfold NoWrap at hn'
  simp only [← Nat.add_assoc] at hn'
  refine ⟨Mapped.of_kept (fun i hi => ?_) hk, by unfold NoWrap; omega⟩
  have hfm := hpre.fMap (WIN - 40 + i) (by omega)
  have : WB m + BitVec.ofNat 64 (WIN - 40 + i) = G m - BitVec.ofNat 64 40 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hb]
    omega
  rwa [this] at hfm

omit [XHostV] [AllocModel] in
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

/-- A word of a block allocated since the entry, through a change in the frame and windows. -/
theorem blk_word {m : MachineData} (hP : Pre m) {d d' : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (WB m) (WIN + 41712) q) {j : Nat}
    (hj : 8 * j + 8 ≤ n) : word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j)) :=
  hf.word fun i hi h => blk_out hP hb (i := 8 * j + i) (by omega)
    (.inl (hX _ (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)))

theorem SAt.keepF {m : MachineData} (hP : Pre m) {g : Nat} {sP : BitVec 64} {r : Nat} {d d' : DataMem}
    (hb : Blk m d sP 102400) (h : SAt m g sP r d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (WB m) (WIN + 41712) q) : SAt m g sP r d' := fun k hk => by
  rw [blk_word hP hb hf hX (by omega)]
  exact h k hk

theorem OutAt.keepF {m : MachineData} (hP : Pre m) {g : Nat} {oP : BitVec 64} {n : Nat} {d d' : DataMem}
    (hb : Blk m d oP (8 * lenOf m)) (h : OutAt m g oP n d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (WB m) (WIN + 41712) q) : OutAt m g oP n d' := fun j hj => by
  rw [blk_word hP hb hf hX (by omega)]
  exact h j hj

/-- A frame word outside a `memset`'s range and red zone. -/
theorem fw_mset {m : MachineData} (hP : Pre m) {d d' : DataMem} {lo n o : Nat}
    (hf : SameOutside d d' fun q => InRange (G m + BitVec.ofNat 64 lo) n q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q)
    (h1 : o + 8 ≤ lo ∨ lo + n ≤ o) (h2 : lo + n < 41720) (h3 : o + 8 ≤ 41720) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
  hf.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h
    · exact notIn_fr2 hP (by omega) h2 (by omega) h
    · exact below_notIn' hP (by decide) (by omega) h

/-- **`memset(G + o, 0, n)`** from the frame: the range zero, the frame's words and the callee-saved registers kept,
every other byte as it was but the red zone. -/
theorem mset_call {k i : Nat} {m : MachineData} (hpre : PreR m)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {E : Env} {st : MachineState}
    {ws : List (Nat × BitVec 64)} (hws : InFrame ws) (hcf : CallFrame m (G m) ws st.data)
    (hpc : Stop.Ok E k st (.call "memset" i)) (hsp : rspOf st.data = G m) {o n : Nat}
    (hdi : reg st.data .rdi = G m + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = 0)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 n) (h8 : 8 ≤ o) (hon : o + n ≤ 41712)
    (hw : wsOff ws o (o + n) = true) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem
        (fun q => InRange (G m + BitVec.ofNat 64 o) n q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q) →
      Kept st.data.dmem st'.data.dmem → st'.data.df = st.data.df →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ j, j + 8 ≤ n → word st'.data.dmem (G m + BitVec.ofNat 64 (o + j)) = 0) →
      Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  have hP := hpre.toPre
  obtain ⟨e, hG, hr⟩ := nums hP
  have hal := hpre.al
  have hw96 : 96 ≤ WIN := by unfold WIN; omega
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  obtain ⟨hmZ, hnZ⟩ := zone_ok hP hcf.kept
  have hb : (G m - BitVec.ofNat 64 40).toNat = (G m).toNat - 40 := toNat_below (by omega)
  have hd1 : Memset.dst st.data = G m + BitVec.ofNat 64 o := hdi
  have hn1 : Memset.len st.data = n := by
    unfold Memset.len
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb1 : Memset.byte st.data = 0 := by unfold Memset.byte; rw [hsi]; rfl
  have hz1 : Memset.zone st.data = G m - BitVec.ofNat 64 40 := by unfold Memset.zone; rw [hsp]
  have hmO : Mapped st.data.dmem (G m + BitVec.ofNat 64 o) n := hmG.shift (by omega)
  have hpreM : Memset.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hn1, hz1]
    · exact hmO
    · unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · exact hmZ
    · exact hnZ
    · unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), hb]
      omega
    · rw [hsp]
      have : (rspOf m).toNat = (G m).toNat + 41712 := hr.symm
      omega
    · exact hcf.df.trans hP.df
  refine CallFrame.step (env := E) hcf hpc hms hpreM
    (X := fun q => InRange (Memset.dst st.data) (Memset.len st.data) q ∨ InRange (Memset.zone st.data) 40 q)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs => ?_
  · intro p hp j hj h
    rw [hd1, hn1, hz1] at h
    rcases h with h | h
    · exact ws_off hP hw (o := o) (n := n) (Nat.le_refl _) (Nat.le_refl _) (by omega) p hp j hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact below_notIn' hP (by decide) (by have := hws p hp; omega) h
  have hfc := hq.2.2.1
  have hsv := hq.2.2.2
  have hbytes := hq.1
  rw [hd1, hn1, hz1] at hfc
  rw [hd1, hn1, hb1] at hbytes
  refine cont st2 hpc2 (by rw [hsp2, hsp]) hcf2 hfc hsv.2.1 hsv.2.2 hcs fun j hj => ?_
  rw [add_ofNat_add]
  exact word_zero_of hbytes (hmO.of_kept hsv.2.1) hj

/-- The writes of `yH`'s `memset` leaf and of `memset(C)`: frame and window bytes, not `keep`'s. -/
def X314 (m : MachineData) (q : BitVec 64) : Prop :=
  (∃ p ∈ [(0, 0, 8), (0, 80, 88), (0, 96, 104)], InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) ∨
    (InRange (G m + BitVec.ofNat 64 704) 20480 q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q)

theorem x314_in {m : MachineData} (hP : Pre m) {q : BitVec 64} (h : X314 m q) : InRange (WB m) (WIN + 41712) q := by
  rcases h with ⟨p, hp, h⟩ | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact fr_in0 hP h (by decide)
  · exact fr_in0 hP h (by decide)
  · exact below_in' hP (by decide) h

theorem x314_23 {m : MachineData} (hP : Pre m) : ¬X314 m (G m + BitVec.ofNat 64 23) := by
  rintro (⟨p, hp, h⟩ | h | h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact notIn_fr2 hP (by decide) (by decide) (by decide) h
  · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
  · exact below_notIn' hP (by decide) (by decide) h

omit [XHostV] in
theorem RB.next {m : MachineData} {g : Nat} {sP uP oP : BitVec 64} {r : Nat} {d d' : MachineData}
    (h : RB m g sP uP oP r d) (hrf : RF m g sP uP oP d')
    (h80 : word d'.dmem (G m + BitVec.ofNat 64 80) = word d.dmem (G m + BitVec.ofNat 64 80))
    (h96 : word d'.dmem (G m + BitVec.ofNat 64 96) = word d.dmem (G m + BitVec.ofNat 64 96))
    (h14 : reg d' .r14 = reg d .r14) (hout : OutAt m g oP (wrOf m r) d'.dmem) : RB m g sP uP oP r d' :=
  ⟨hrf, h.r1, h.rl, h80.trans h.w80, h96.trans h.w96, h14.trans h.r14, hout⟩

omit [XHostV] [AllocModel] in
theorem TK.next {m : MachineData} {sP : BitVec 64} {d d' : MachineData} (h : TK m sP d)
    (hr : ∀ q, calleeSaved q = true → d'.regs.get64 q = d.regs.get64 q) : TK m sP d' :=
  ⟨(hr .r12 rfl).trans h.r12, (hr .rbx rfl).trans h.rbx, (hr .r15 rfl).trans h.r15, (hr .rbp rfl).trans h.rbp⟩

omit [XHostV] [AllocModel] in
theorem wsR_off (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) : wsOff (wsR m g sP uP oP) 704 41664 = true := by
  simp [wsOff, wsR, wsB, wsG, wsE, wsX]

omit [XHostV] [AllocModel] in
theorem val_ne [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 x (.lit c))).eval E = true) (hx : x.eval E = BitVec.ofNat 64 a) : a ≠ c := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.neq_t h)
  simp only [Sym.eval, hx, BitVec.toNat_ofNat] at h1
  omega

omit [XHostV] [AllocModel] in
theorem val_eq [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 x (.lit c))).eval E = false) (hx : x.eval E = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) : a = c := by
  have h1 := congrArg BitVec.toNat (NC7Conds.neq_f h)
  simp only [Sym.eval, hx, BitVec.toNat_ofNat] at h1
  omega

omit [XHostV] [AllocModel] in
theorem add1_val [Labels] {E : Env} {x : Sym} {a : Nat} (hx : x.eval E = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 x (.lit 1)).eval E = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHostV] [AllocModel] in
theorem ptr_eval' [Labels] {E : Env} {r : Nat} {b : BitVec 64} {sz : Nat} (h : E.regions[r]? = some (b, sz)) {i : Int}
    {n : Nat} (hn : i = n) : (Sym.ptr r i).eval E = b + BitVec.ofNat 64 n := by
  subst hn
  exact eval_ptr h n

/-- `((v mod 2 ^ 32) & 63) << 6` in 32 bits: a position's byte offset in a lane. -/
def fz (v : BitVec 64) : BitVec 64 :=
  BinOp.apply .shl .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 v) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 6)

omit [XHostV] [AllocModel] in
theorem fz_ok : ∀ a < 128, fz (BitVec.ofNat 64 a) = BitVec.ofNat 64 (64 * (a % 64)) := by decide +kernel

omit [XHostV] [AllocModel] in
theorem zmS_eval [Labels] {E : Env} {a : Nat} (h : E.regs .r9 = BitVec.ofNat 64 a) (ha : a < 128) :
    NC7Turns.zmS.eval E = BitVec.ofNat 64 (64 * (a % 64)) := by
  show fz (E.regs .r9) = _
  rw [h]
  exact fz_ok a ha

omit [XHostV] [AllocModel] in
theorem zS_eval [Labels] {E : Env} {a : Nat} (h : E.regs .r8 = BitVec.ofNat 64 a) (ha : a < 128) :
    NC7Turns.zS.eval E = BitVec.ofNat 64 (64 * (a % 64)) := by
  show fz (E.regs .r8) = _
  rw [h]
  exact fz_ok a ha

omit [XHostV] [AllocModel] in
theorem r8S_eval [Labels] {E : Env} {z x : Nat} (hdi : E.regs .rdi = BitVec.ofNat 64 z)
    (hdx : E.regs .rdx = BitVec.ofNat 64 (64 * x)) (hz : z < 64) (hx : x < 5) :
    NC7Turns.r8S.eval E = BitVec.ofNat 64 (64 * z + 4096 * x) := by
  simp only [NC7Turns.r8S, Sym.eval]
  rw [shl_eq _ rfl]
  simp only [BinOp.apply, low_W64, ext_W64, hdi, hdx, BitVec.toNat_add, BitVec.toNat_ofNat]
  congr 1
  omega

omit [XHostV] [AllocModel] in
theorem neg696 (b : BitVec 64) (t : Nat) :
    b + BitVec.ofNat 64 8 + BitVec.ofNat 64 t = b + BitVec.ofNat 64 (704 + t) + BitVec.ofInt 64 (-696) := by
  have h : BitVec.ofInt 64 (-696) = -BitVec.ofNat 64 696 := by decide
  rw [h, ← BitVec.sub_eq_add_neg, show 704 + t = 8 + t + 696 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_sub_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHostV] [AllocModel] in
theorem add_off2 (b : BitVec 64) {a d e : Nat} (h : a = d + e) :
    b + BitVec.ofNat 64 a = b + BitVec.ofNat 64 d + BitVec.ofNat 64 e := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

omit [XHostV] [AllocModel] in
theorem add_off3 (b : BitVec 64) {a c d e : Nat} (h : a + c = d + e) :
    b + BitVec.ofNat 64 a + BitVec.ofNat 64 c = b + BitVec.ofNat 64 d + BitVec.ofNat 64 e := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, h]

omit [XHostV] [AllocModel] in
theorem xor_congr {a b c d : BitVec 64} (h1 : a = c) (h2 : b = d) : a ^^^ b = c ^^^ d := by
  rw [h1, h2]

end

end X86.Pilot.NC7Round2
