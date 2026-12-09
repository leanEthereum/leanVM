module

public import NativeRustcX64.WotsLeaf.Loop

/-!
# Running the digits' loop of `wots_leaf` (x86-64)

`loop_step`: a turn of `b2` writes the digits `2 j`, `2 j + 1` of `E` (`digitAt`) at `2344 + 2 j`
and goes on to the next turn, or to `b3` after the last. `loop_run`: from turn `j` with the digits
below `2 j` stored, the machine reaches `b3` with the 72 digits at `2344`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

public section

/-- The frame's bytes `a .. a + n` as addresses. -/
theorem Run.inRange_off_iff [Labels] (r : Run) (hpre : r.Pre) {a n : Nat} (h : a + n ≤ 3688)
    (p : BitVec 64) :
    InRange (r.off a) n p ↔ r.base.toNat + a ≤ p.toNat ∧ p.toNat < r.base.toNat + a + n := by
  have hb := r.base_toNat hpre
  rw [Sym.inRange_iff (by rw [r.off_toNat hpre (by omega)]; omega), r.off_toNat hpre (by omega)]

/-- Digit `i` of the bytes `E`: `(byte (i / 4) >> (6 - 2 (i % 4))) & 3`, as a byte. -/
@[expose] def digitAt (E : List UInt8) (i : Nat) : UInt8 :=
  UInt8.ofNat ((E.getD (i / 4) 0).toNat >>> (6 - 2 * (i % 4)) % 4)

/-- The model's digit is `digitAt`. -/
theorem digits_getD (E : List UInt8) {i : Nat} (hi : i < 72) : (digits E).getD i 0 = digitAt E i := by
  have key : ∀ b : UInt8, ∀ k < 4, ((b >>> (6 - 2 * k).toUInt8) &&& (3 : UInt8)) =
      UInt8.ofNat (b.toNat >>> (6 - 2 * k) % 4) := by decide
  simp only [digits, digitAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    hi, Option.map_some, Option.getD_some]
  exact key _ _ (Nat.mod_lt _ (by decide))

/-- **A digit's value**: the byte `n` shifted right by `s` and masked. -/
theorem dig_val : ∀ n < 256, ∀ s < 8,
    (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8
      (BinOp.apply .merge .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
        (BinOp.apply .shr .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 s)))
      (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
        (BinOp.apply .shr .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
          (BitVec.ofNat 64 s))) (BitVec.ofNat 64 3)))).toNat = n >>> s % 4 := by
  decide +kernel

theorem load_one [Labels] {env : Env} {r off : Nat} {b : UInt8}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) [b]) :
    env.load r off 1 = BitVec.ofNat 64 b.toNat := by
  rw [Env.load_of_bytesAt (n := 1) rfl h]
  show BitVec.ofInt 64 (0 * 256 + (b.toNat : Int)) = _
  simp

theorem drop_take_one {x : List UInt8} {i : Nat} (hi : i < x.length) :
    (x.drop i).take 1 = [x.getD i 0] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem findWrite_loopWrites (j t : Nat) (ht : t < 2) :
    findWrite 0 (2344 + 2 * j + t) (loopWrites j) = some (digW (j / 2) (6 - 4 * (j % 2) - 2 * t), 0) := by
  have hm : j % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases t
  · simp [findWrite, loopWrites]
  · simp only [findWrite, loopWrites, Nat.mul_one]
    rw [show 6 - 4 * (j % 2) - 2 = 4 - 4 * (j % 2) by omega]
    simp

/-- A turn's digit as the executor evaluates it. -/
theorem eval_digW [Labels] (env : Env) {E : List UInt8} {b s : Nat} (_hb : b < E.length) (hs : s < 8)
    (h : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 (1048 + b)) [E.getD b 0]) :
    byteOf ((digW b s).eval env) 0 = UInt8.ofNat ((E.getD b 0).toNat >>> s % 4) := by
  have hv : ((digW b s).eval env).toNat = (E.getD b 0).toNat >>> s % 4 := by
    unfold digW
    simp only [Sym.eval, load_one h]
    exact dig_val _ (UInt8.toNat_lt _) s hs
  unfold byteOf
  rw [hv]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]

variable [Host]

theorem label_1_pc {k : Nat} (hp : Placed Sphincs.WotsLeaf.code k) :
    Labels.label label_1 = Host.addrOf (k + b2Offset) :=
  hp.label label_1_at

/-- **A turn of the loop**: turn `j` writes the digits `2 j`, `2 j + 1` at `2344 + 2 j`, and goes
back to the loop's head, or on to `b3` after the last. -/
theorem loop_step (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {j : Nat}
    (hj : j < 36) (m : MachineData) (hF : r.Frame m) {E : List UInt8} (hE : BytesAt m.dmem (r.off 1048) E)
    (hl : 18 ≤ E.length) (h6 : Run.RegIs m .rsi (BitVec.ofNat 64 (2 * j)))
    (h7 : Run.RegIs m .rdx (BitVec.ofNat 64 (4 * j))) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = (if j + 1 = 36 then r.pc b3Offset else r.pc b2Offset) ∧ r.Frame st.data ∧
      Run.RegIs st.data .rsi (BitVec.ofNat 64 (2 * (j + 1))) ∧
      Run.RegIs st.data .rdx (BitVec.ofNat 64 (4 * (j + 1))) ∧
      SameOutside m.dmem st.data.dmem (InRange (r.off (2344 + 2 * j)) 2) ∧
      ∀ t < 2, st.data.dmem.get? (r.off (2344 + 2 * j + t)) = some (digitAt E (2 * j + t)))
      ⟨m, r.pc b2Offset⟩ := by
  have hok := loopOk_all j hj
  rw [loopOk] at hok
  rcases hx : exec b2 (loopInit j) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hxe, hs6⟩, hs7⟩, hssp⟩, hsmem⟩, hfw⟩ := hok
  subst hxe
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0)
    (known := [(.rsi, .lit (2 * j)), (.rdx, .lit (4 * j))]) (labels := []) (bounds := [])
    (aliases := []) ⟨h6, h7, trivial⟩ trivial trivial trivial
  have hbyte : ∀ t < 2, BytesAt (r.env m (fun _ ↦ 0) 0).mem0
      ((r.env m (fun _ ↦ 0) 0).base 0 + BitVec.ofNat 64 (1048 + (j / 2))) [E.getD (j / 2) 0] := by
    intro t _
    have := BytesAt.slice hE (j / 2) 1
    rw [drop_take_one (by omega), Run.off_add] at this
    exact this
  refine blk r hp b2_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st hm' hpc ↦ .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Sym.PcOk, SBool.eval] at hpc
    rw [hpc]
    by_cases hj1 : j + 1 = 36
    · simp only [hj1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [← b2_next]
    · simp only [hj1, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
      rw [label_1_pc hp]; rfl
  · exact Run.Frame.of_match r hpre hF hm' hwf hssp hfw
  · rw [Run.RegIs, show reg st.data .rsi = _ from hm'.regs .rsi _ hs6]
    show BitVec.ofNat 64 (2 * j + 2) = _
    rw [show 2 * (j + 1) = 2 * j + 2 by omega]
  · rw [Run.RegIs, show reg st.data .rdx = _ from hm'.regs .rdx _ hs7]
    show BitVec.ofNat 64 (4 * j + 4) = _
    rw [show 4 * (j + 1) = 4 * j + 4 by omega]
  · refine SameOutside.mono (hm'.sameOutside hwf) fun p hp' ↦ ?_
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hp'
    rw [hsmem] at hw
    simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb' := r.base_toNat hpre
    have ho := r.off_toNat hpre (a := 2344 + 2 * j) (by omega)
    rw [Sym.inRange_iff (by rw [ho]; omega), ho]
    rcases hw with rfl | rfl <;> (simp only [] at hb h1 h2; cases hb; omega)
  · intro t ht
    rw [show r.off (2344 + 2 * j + t) = r.base + BitVec.ofNat 64 (2344 + 2 * j + t) from rfl,
      hm'.mem 0 r.base frameRegion rfl (2344 + 2 * j + t) (by rw [Run.frameRegion_eq]; omega)]
    simp only [Sym.memByte, hsmem, findWrite_loopWrites j t ht]
    apply congrArg some
    rw [eval_digW _ (by omega) (by omega) (hbyte t ht)]
    unfold digitAt
    have e1 : (2 * j + t) / 4 = j / 2 := by omega
    have e2 : 6 - 2 * ((2 * j + t) % 4) = 6 - 4 * (j % 2) - 2 * t := by omega
    rw [e1, e2]


/-- **The loop**: from turn `j` with the digits below `2 j` stored, the machine reaches `b3` with
the 72 digits of `E` at `2344`, `E` and the frame's other bytes kept. -/
theorem loop_run (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {E : List UInt8}
    (hl : E.length = 32) :
    ∀ n j, j + n + 1 = 36 → ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 1048) E →
      Run.RegIs m .rsi (BitVec.ofNat 64 (2 * j)) → Run.RegIs m .rdx (BitVec.ofNat 64 (4 * j)) →
      (∀ t < 2 * j, m.dmem.get? (r.off (2344 + t)) = some (digitAt E t)) →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b3Offset ∧ r.Frame st.data ∧
        BytesAt st.data.dmem (r.off 1048) E ∧
        SameOutside m.dmem st.data.dmem (InRange (r.off (2344 + 2 * j)) (72 - 2 * j)) ∧
        ∀ t < 72, st.data.dmem.get? (r.off (2344 + t)) = some (digitAt E t))
      ⟨m, r.pc b2Offset⟩ := by
  intro n
  induction n with
  | zero =>
    intro j hj m hF hE h6 h7 hd
    refine Eventually.mono (loop_step r hp hpre (by omega) m hF hE (by omega) h6 h7)
      fun st ⟨hpc, hF', _, _, hout, hnew⟩ ↦ ⟨by rw [hpc, Sym.ite_pos (show j + 1 = 36 by omega)], hF',
      bytesAt_of_sameOutside hE hout fun i hi ↦ by
        rw [Run.off_add]
        exact r.not_inRange_off hpre (by omega) (by omega) (.inl (by omega)),
      SameOutside.mono hout fun p hp' ↦ by rwa [show 72 - 2 * j = 2 by omega], fun t ht ↦ ?_⟩
    by_cases htj : t < 2 * j
    · rw [hout _ (r.not_inRange_off hpre (by omega) (by omega) (.inl (by omega)))]
      exact hd t htj
    · have := hnew (t - 2 * j) (by omega)
      rwa [show 2344 + 2 * j + (t - 2 * j) = 2344 + t by omega,
        show 2 * j + (t - 2 * j) = t by omega] at this
  | succ n ih =>
    intro j hj m hF hE h6 h7 hd
    refine Eventually.bind (loop_step r hp hpre (by omega) m hF hE (by omega) h6 h7)
      fun st ⟨hpc, hF', h6', h7', hout, hnew⟩ ↦ ?_
    rw [Sym.ite_neg (show ¬(j + 1 = 36) by omega)] at hpc
    obtain ⟨m', pc⟩ := st
    simp only at hpc
    subst hpc
    have hE' : BytesAt m'.dmem (r.off 1048) E := bytesAt_of_sameOutside hE hout fun i hi ↦ by
      rw [Run.off_add]
      exact r.not_inRange_off hpre (by omega) (by omega) (.inl (by omega))
    have hd' : ∀ t < 2 * (j + 1), m'.dmem.get? (r.off (2344 + t)) = some (digitAt E t) := by
      intro t ht
      by_cases htj : t < 2 * j
      · rw [hout _ (r.not_inRange_off hpre (by omega) (by omega) (.inl (by omega)))]
        exact hd t htj
      · have := hnew (t - 2 * j) (by omega)
        rwa [show 2344 + 2 * j + (t - 2 * j) = 2344 + t by omega,
          show 2 * j + (t - 2 * j) = t by omega] at this
    refine Eventually.mono (ih (j + 1) (by omega) m' hF' hE' h6' h7' hd')
      fun st ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, ?_, h5⟩
    intro p hp'
    rw [h4 p fun h ↦ hp' ?_, hout p fun h ↦ hp' ?_]
    · rw [r.inRange_off_iff hpre (by omega)] at h ⊢
      omega
    · rw [r.inRange_off_iff hpre (by omega)] at h ⊢
      omega

end

end NativeRustcX64.WotsLeafProof
