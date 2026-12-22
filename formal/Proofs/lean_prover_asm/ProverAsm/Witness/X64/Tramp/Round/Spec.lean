module

public import ProverAsm.Witness.X64.Tramp.Round.Iota
public meta import ProverAsm.Witness.X64.Tramp.Round.Walks

/-!
# A round of `block`'s loop (item 3)

`roundSpec`: `linear`'s contract (`LinearSpec`) gives `RoundSpec`, a round of `block`'s loop
without an extent (directives `586` to `718` of `run`'s trampoline). The round, from a state with
`RoundPre`:

1. `wA`: RDI the state, RSI `u`, the call of `positions::linear`, whose contract writes `u'`, the
   linear map of the state (`linear_wordBytes`), into `u`;
2. `wB`: the capacity word `-1` (no extent), RAX the state plus 32, RBX the next round;
3. χ (`Chi`): the state's words χ of `u'`;
4. ι (`Iota`): the words of the positions whose bit of the round constant is set inverted.

Memory changes only in the state, `u` and the stack below the frame (`W0`: `linear`'s stack and the
return address its call pushes).
-/

namespace ProverAsm.Witness.X64.Tramp.Round

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Statement.Keccak (LinearSpec LinearPre LinearPost linearStack linearTables linearSym positionsBytes rcBytes rcLabel FrameDf Frame)
open ProverAsm.Statement (TablesAt TableAt BufAt ApartTables stackOf tableAlign)
open ProverAsm.Model.KeccakGkr.Witness (Buf linearB)
open LeanVM.Parameters (keccakRC)

/-! ## Addresses -/

public section

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := h.symm

/-- A range inside another. -/
theorem inRange_mono {a b p : BitVec 64} {n N : Nat} (ha : NoWrap a n) (hb : NoWrap b N)
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ b.toNat + N) (h : InRange a n p) :
    InRange b N p := by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h
  rw [inRange_iff hb]
  omega

/-- The byte at offset `o` of a range is in it. -/
theorem inRange_off {a : BitVec 64} {n o : Nat} (ha : NoWrap a n) (ho : o < n) :
    InRange a n (a + BitVec.ofNat 64 o) := by
  unfold NoWrap at ha
  rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of a range apart from another is not in it. -/
theorem not_inRange_apart {a A : BitVec 64} {n N o : Nat} (hap : Apart A N a n) (hA : NoWrap A N)
    (ha : NoWrap a n) (ho : o < n) : ¬ InRange A N (a + BitVec.ofNat 64 o) := by
  unfold Apart NoWrap at *
  rw [inRange_iff hA, toNat_add_ofNat _ _ (by omega)]
  omega

theorem toNat_sub_ofNat {f : BitVec 64} {n : Nat} (h : n ≤ f.toNat) :
    (f - BitVec.ofNat 64 n).toNat = f.toNat - n := by
  have := f.isLt
  rw [toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

/-- The return address's slot below the frame, as region 0 of the walks from its offset `8`. -/
theorem below_addr (f : BitVec 64) (o : Nat) :
    f - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + o) = f + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The bytes of a frame word. -/
theorem frame_bytes {m : MachineData} (hF : FrameOk m) {o : Nat} (ho : o + 8 ≤ frameBytes) :
    WordBytes m.dmem (rspOf m + BitVec.ofNat 64 o) (BitVec.ofNat 64 (frameWord m o)) :=
  wordBytes_wordOf fun i hi ↦ by
    rw [addr_add]
    exact hF.2.1 _ (by omega)

/-- Byte `L·k + t` of a concatenation of lists of length `L` is byte `t` of list `k`. -/
theorem getElem_flatMap {α : Type} {f : α → List UInt8} {L : Nat} (hf : ∀ a, (f a).length = L) :
    ∀ (l : List α) (k t : Nat) (hk : k < l.length), t < L →
      (l.flatMap f)[L * k + t]? = (f l[k])[t]?
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | a :: l, k, t, hk, ht => by
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [List.getElem?_append_left (by rw [hf]; omega), Nat.mul_zero, Nat.zero_add]
      rfl
    · rw [List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), hf,
        show L * (k + 1) + t - L = L * k + t by rw [Nat.mul_succ]; omega,
        getElem_flatMap hf l k t (by simpa using hk) ht]
      rfl

/-- Word `i` of the round constants, as `rcBytes` holds it. -/
theorem rcBytes_word {i t : Nat} (hi : i < 24) (ht : t < 8) :
    rcBytes[8 * i + t]? = some (Sym.byteOf (keccakRC.getD i 0).toBitVec t) := by
  have hl : keccakRC.length = 24 := rfl
  rw [rcBytes, getElem_flatMap (fun _ ↦ by simp [LeanVM.Protocol.KeccakHash.wordBytes]) keccakRC i t
    (by omega) ht, wordBytes_getElem? _ ht, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem linearTables_pos : ∀ t ∈ linearTables, 0 < t.2.length := by decide +kernel

end

/-! ## The round -/

section
variable [Host] {k : Nat}

/-- The bytes a round may change: the state, `u`, and the `roundStack` bytes below the frame. -/
def W0 (st u f : BitVec 64) (p : BitVec 64) : Prop :=
  InRange st 102400 p ∨ InRange u 102400 p ∨ InRange (f - BitVec.ofNat 64 roundStack) roundStack p

omit [Host] in
theorem W0_of_st {st u f p : BitVec 64} (h : InRange st 102400 p) : W0 st u f p := .inl h

omit [Host] in
theorem W0_of_u {st u f p : BitVec 64} (h : InRange u 102400 p) : W0 st u f p := .inr (.inl h)

omit [Host] in
theorem W0_of_below {st u f p : BitVec 64} (h : InRange (f - BitVec.ofNat 64 roundStack) roundStack p) :
    W0 st u f p := .inr (.inr h)

omit [Host] in
/-- Two sums of an address and an offset that do not wrap are equal when their values are. -/
theorem addr_eq {a b : BitVec 64} {x y : Nat} (h : a.toNat + x = b.toNat + y)
    (hlt : a.toNat + x < 2 ^ 64) : a + BitVec.ofNat 64 x = b + BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ hlt, toNat_add_ofNat _ _ (by omega), h]

omit [Host] in
/-- χ on the words of `U`, word by word. -/
theorem chi_eq_chiWord (U st : Buf) {k : Nat} (hk : k < 12800) :
    ProverAsm.Model.KeccakGkr.Witness.chi U st k = chiWord U k := by
  have := ProverAsm.Model.KeccakGkr.Witness.chi_at U st (j := k / 8) (w := k % 8) (by omega)
    (by omega)
  rw [show 8 * (k / 8) + k % 8 = k by omega] at this
  rw [this, chiWord]

omit [Host] in
/-- A one-region environment's regions are apart: there is no second one. -/
theorem one_region {regions : List (BitVec 64 × Nat)} (hl : regions.length = 1) {r r' : Nat}
    {b b' : BitVec 64} {n n' : Nat} (hne : r ≠ r') (hb : regions[r]? = some (b, n))
    (hb' : regions[r']? = some (b', n')) : False := by
  have h1 := (List.getElem?_eq_some_iff.mp hb).1
  have h2 := (List.getElem?_eq_some_iff.mp hb').1
  omega

/-- **A round** (item 3): `linear`'s contract gives the round's. -/
public theorem roundSpec (hp : Placed runCode k) (hlin : LinearSpec) : RoundSpec k := by
  intro m hpre
  simp only [RoundPre, stateBytes] at hpre
  generalize hst : BitVec.ofNat 64 (frameWord m 0) = st at hpre
  generalize hu : BitVec.ofNat 64 (frameWord m 8) = u at hpre
  obtain ⟨hF, hB, hr1, hr24, h40, h64, h12, h14, hstM, hstNw, huM, huNw, hap, hFB, hlt, hrct, hdf⟩ :=
    hpre
  -- The frame `f`, the stack below it.
  have hrs : roundStack = 40992 := rfl
  have hls : linearStack = 40984 := rfl
  have hfb : frameBytes = 1312 := rfl
  have hFnw : (rspOf m).toNat + 1312 ≤ 2 ^ 64 := hF.2.2
  have hFge : 40992 ≤ (rspOf m).toNat := hB.1
  have hBt : (rspOf m - BitVec.ofNat 64 roundStack).toNat = (rspOf m).toNat - 40992 :=
    toNat_sub_ofNat hB.1
  have hf8 : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := toNat_sub_ofNat (by omega)
  have hBnw : NoWrap (rspOf m - BitVec.ofNat 64 roundStack) roundStack := by
    unfold NoWrap; omega
  have hstNw' : st.toNat + 102400 ≤ 2 ^ 64 := hstNw
  have huNw' : u.toNat + 102400 ≤ 2 ^ 64 := huNw
  -- The bytes below the frame, and those of the frame, are in `FrameAndBelow`.
  have hbelowFB : ∀ p, InRange (rspOf m - BitVec.ofNat 64 roundStack) roundStack p →
      FrameAndBelow m roundStack p := fun p hp' ↦
    inRange_mono hBnw (by unfold NoWrap; omega) (Nat.le_refl _) (by omega) hp'
  have hb8 : ∀ p, InRange (rspOf m - BitVec.ofNat 64 8) 8 p →
      InRange (rspOf m - BitVec.ofNat 64 roundStack) roundStack p := fun p hp' ↦
    inRange_mono (by unfold NoWrap; omega) hBnw (by omega) (by omega) hp'
  have hfrFB : ∀ o < 1312, FrameAndBelow m roundStack (rspOf m + BitVec.ofNat 64 o) := fun o ho ↦ by
    unfold FrameAndBelow
    rw [inRange_iff (by omega), hBt, toNat_add_ofNat _ _ (by omega)]
    omega
  have hfrW : ∀ o < 1312, ¬ W0 st u (rspOf m) (rspOf m + BitVec.ofNat 64 o) := fun o ho hw ↦ by
    obtain ⟨h1, h2⟩ := hFB _ (hfrFB o ho)
    rcases hw with h | h | h
    · exact h1 h
    · exact h2 h
    · rw [inRange_iff hBnw, hBt, toNat_add_ofNat _ _ (by omega)] at h
      omega
  -- A table's bytes are not written.
  have htW : ∀ {t : Label × List UInt8}, TableOff m.dmem t (fun p ↦ InRange st 102400 p ∨
      InRange u 102400 p ∨ FrameAndBelow m roundStack p) → ∀ i < t.2.length,
      ¬ W0 st u (rspOf m) ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun ht i hi hw ↦
    ht.2.2.2 i hi (hw.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (hbelowFB _ h)))
  -- The state's and `u`'s bytes are not below the frame.
  have hstB : Apart st 102400 (rspOf m - BitVec.ofNat 64 roundStack) roundStack :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hBnw hstNw fun i hi h ↦
      (hFB _ (hbelowFB _ (inRange_off hBnw hi))).1 h)
  have huB : Apart u 102400 (rspOf m - BitVec.ofNat 64 roundStack) roundStack :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hBnw huNw fun i hi h ↦
      (hFB _ (hbelowFB _ (inRange_off hBnw hi))).2 h)
  /- 1. To the call of `linear`. -/
  let aEnv : Env := aT.env m [(rspOf m - BitVec.ofNat 64 8, 1320)]
    (fun j ↦ if j = 22 then st else u) (Host.addrOf (k + callRet)).toBitVec
  have hmapA : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 1320 := fun i hi ↦ by
    by_cases hi8 : i < 8
    · rw [addr_eq (b := rspOf m - BitVec.ofNat 64 roundStack) (y := 40984 + i) (by omega) (by omega)]
      exact hB.2 _ (by omega)
    · rw [addr_eq (b := rspOf m) (y := i - 8) (by omega) (by omega)]
      exact hF.2.1 _ (by omega)
  have hwfA : aEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hmapA, show (rspOf m - BitVec.ofNat 64 8).toNat + 1320 ≤ 2 ^ 64 by omega⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (one_region rfl hne hb hb').elim
  have hmA : Match aEnv aT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, aT, frameSize]) (fun p hp ↦ ?_) (by simp [aT]) (by simp [aT])
      (by simp [aT]) (fun w hw i hi ↦ ?_) (by simp [aT])
    · simp only [aT, List.mem_singleton] at hp
      subst hp
      show rspOf m = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
    · simp only [aT, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hi8 : i < 8 := by rcases hw with rfl | rfl <;> exact hi
      have hfw : ∀ o, o + 8 ≤ frameBytes → m.dmem.get? (rspOf m - BitVec.ofNat 64 8 +
          BitVec.ofNat 64 (8 + o + i)) = some (Sym.byteOf (BitVec.ofNat 64 (frameWord m o)) i) :=
        fun o ho ↦ by
          rw [Nat.add_assoc, below_addr, ← addr_add]
          exact frame_bytes hF ho i hi8
      rcases hw with rfl | rfl
      · exact (hfw 0 (by decide)).trans (by rw [hst]; rfl)
      · exact (hfw 8 (by decide)).trans (by rw [hu]; rfl)
  obtain ⟨hAsp, hAdi, hAsi, hA13, hAkeep, hAw⟩ := wA_facts
  refine walk_then hp wA hwfA ⟨rfl, trivial⟩ rfl hmA ⟨fun s ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hsA : SameOutside m.dmem s.data.dmem (InRange (rspOf m - BitVec.ofNat 64 8) 8) :=
    (hm.sameOutside_within hwfA hAw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [aEnv, Tpl.env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
  have hkA : Kept m.dmem s.data.dmem := hm.kept_ro hwfA
  have hkeepA : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], reg s.data r = reg m r := fun r hr ↦
    Match.reg_eq hmA hm (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl) (hAkeep r hr)
  have hspA : rspOf s.data = rspOf m - BitVec.ofNat 64 8 := by
    refine (hm.regs .rsp _ hAsp).trans ?_
    show rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdiA : reg s.data .rdi = st := hm.regs .rdi _ hAdi
  have hsiA : reg s.data .rsi = u := hm.regs .rsi _ hAsi
  have h13A : reg s.data .r13 = reg m .rbx := hm.regs .r13 _ hA13
  have hdfA : s.data.df = false := hm.df.trans hdf
  -- What is not written stays.
  have hnotA : ∀ p, (InRange st 102400 p ∨ InRange u 102400 p ∨ FrameAndBelow m roundStack p →
      False) → ¬ InRange (rspOf m - BitVec.ofNat 64 8) 8 p := fun p hp h ↦
    hp (.inr (.inr (hbelowFB _ (hb8 _ h))))
  -- `linear`'s precondition.
  have hstk : stackOf s.data linearStack = rspOf m - BitVec.ofNat 64 roundStack := by
    unfold stackOf
    rw [hspA, BitVec.sub_sub, ← BitVec.ofNat_add]
    rfl
  have hpreL : LinearPre s.data := by
    simp only [LinearPre, hdiA, hsiA, show positionsBytes = 102400 from rfl]
    refine ⟨hdfA, ⟨by rw [hspA, hf8]; show 40984 ≤ _; omega, by rw [hspA, hf8]; omega, ?_⟩,
      fun t ht ↦ ?_, ⟨fun i hi ↦ hkA _ (hstM i hi), hstNw, by rw [hstk]; exact hstB⟩,
      ⟨fun i hi ↦ hkA _ (huM i hi), huNw, by rw [hstk]; exact huB⟩, apart_symm hap,
      fun t ht ↦ ?_⟩
    · rw [show rspOf s.data - BitVec.ofNat 64 linearStack = stackOf s.data linearStack from rfl, hstk]
      exact fun i hi ↦ hkA _ (hB.2 i hi)
    · obtain ⟨hby, hnw, hal, hnot⟩ := hlt t ht
      have hpos := linearTables_pos t ht
      refine ⟨fun i hi ↦ (hsA _ fun h ↦ hnot i hi (.inr (.inr (hbelowFB _ (hb8 _ h))))).trans
        (hby i hi), ⟨fun i hi ↦ ?_, hnw, ?_⟩, hal⟩
      · rw [hsA _ fun h ↦ hnot i hi (.inr (.inr (hbelowFB _ (hb8 _ h)))), hby i hi]
        rfl
      · rw [hstk]
        exact apart_of_not_inRange hpos (by decide) hnw hBnw fun i hi h ↦
          hnot i hi (.inr (.inr (hbelowFB _ h)))
    · obtain ⟨-, hnw, -, hnot⟩ := hlt t ht
      exact apart_symm (apart_of_not_inRange (linearTables_pos t ht) (by decide) hnw huNw
        fun i hi h ↦ hnot i hi (.inr (.inl h)))
  /- 2. `linear`: `u` the linear map of the state. -/
  let U : Buf := linearB (bufOf m.dmem st) (bufOf m.dmem u)
  have hbufSt : ∀ j < 12800, bufOf m.dmem st j = bufOf s.data.dmem st j := fun j hj ↦ by
    unfold bufOf
    rw [ProverAsm.Runtime.wordOf_congr fun i hi ↦ (hsA _ fun h ↦ ?_).symm]
    rw [addr_add] at h
    exact (hFB _ (hbelowFB _ (hb8 _ h))).1 (inRange_off hstNw (by omega))
  refine (Spec.apply hlin (s := s) hpc.1 hpreL).bind fun s2 ⟨hpc2, hsp2, hpost⟩ ↦ ?_
  simp only [LinearPost, FrameDf, Frame, hdiA, hsiA, show positionsBytes = 102400 from rfl] at hpost
  obtain ⟨hby2, ⟨hs2', hsv2⟩, hdf2⟩ := hpost
  have hU2 : ∀ j < 12800, WordBytes s2.data.dmem (u + BitVec.ofNat 64 (8 * j)) (U j).toBitVec :=
    fun j hj ↦ linear_wordBytes (fun i hi ↦ hkA _ (hstM i hi)) hby2 hbufSt _ hj
  have hs2 : SameOutside m.dmem s2.data.dmem (W0 st u (rspOf m)) :=
    (hsA.trans hs2').mono fun p h ↦ by
      rcases h with h | h | h
      · exact W0_of_below (hb8 _ h)
      · exact W0_of_u h
      · rw [hstk] at h
        exact W0_of_below (inRange_mono (n := linearStack) (by unfold NoWrap at hBnw ⊢; omega) hBnw
          (Nat.le_refl _) (by rw [hrs]; show _ + 40984 ≤ _; omega) h)
  have hk2 : Kept m.dmem s2.data.dmem := fun p hp' ↦ hsv2.2 _ (hkA p hp')
  have hsv : ∀ r, calleeSaved r = true → reg s2.data r = reg s.data r := hsv2.1
  have hsp2' : rspOf s2.data = rspOf m := by
    rw [hsp2, hspA, BitVec.sub_add_cancel]
  have hpc2' : s2.pc = Host.addrOf (k + callRet) := hpc2.trans hpc.2
  have hframe2 : ∀ o < 1312, s2.data.dmem.get? (rspOf m + BitVec.ofNat 64 o) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 o) := fun o ho ↦ hs2 _ (hfrW o ho)
  /- 3. To χ's lane loop: no extent, RAX the state plus 32, RBX the next round. -/
  let bEnv : Env := bT.env s2.data [(rspOf m - BitVec.ofNat 64 8, 1320)] fun _ ↦ st + 32#64
  have hwfB : bEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨fun i hi ↦ hk2 _ (hmapA i hi),
          show (rspOf m - BitVec.ofNat 64 8).toNat + 1320 ≤ 2 ^ 64 by omega⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (one_region rfl hne hb hb').elim
  have hmB : Match bEnv bT.S s2.data := by
    refine Tpl.match_of (by simp [RegionsOk, bT, frameSize]) (fun p hp ↦ ?_) (by simp [bT])
      (by simp [bT]) (by simp [bT]) (fun w hw i hi ↦ ?_) (by simp [bT])
    · simp only [bT, List.mem_singleton] at hp
      subst hp
      show rspOf s2.data = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel, hsp2']
    · simp only [bT, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hi8 : i < 8 := by rcases hw with rfl | rfl <;> exact hi
      have hfw : ∀ o, o + 8 ≤ frameBytes → s2.data.dmem.get? (rspOf m - BitVec.ofNat 64 8 +
          BitVec.ofNat 64 (8 + o + i)) = some (Sym.byteOf (BitVec.ofNat 64 (frameWord m o)) i) :=
        fun o ho ↦ by
          rw [Nat.add_assoc, below_addr, hframe2 _ (by rw [hfb] at ho; omega), ← addr_add]
          exact frame_bytes hF ho i hi8
      rcases hw with rfl | rfl
      · exact (hfw 40 (by decide)).trans (by rw [h40]; rfl)
      · refine (hfw 64 (by decide)).trans ?_
        rw [h64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl
  obtain ⟨hBax, hBbx, hBcx, hBdx, hBsp, hBkeep, hBmem⟩ := wB_facts
  obtain ⟨d2, pc2⟩ := s2
  simp only at hpc2'
  subst hpc2'
  refine walk_then hp wB hwfB ⟨trivial, trivial⟩ rfl hmB ⟨fun s3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hsame3 : ∀ p, s3.data.dmem.get? p = d2.dmem.get? p := fun p ↦
    hm3.sameOutside_within hwfB (lim := []) (by simp [writesWithin, hBmem]) p (by simp)
  have hkeepB : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg s3.data r = reg d2 r := fun r hr ↦
    Match.reg_eq hmB hm3 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl) (hBkeep r hr)
  have hsp3 : rspOf s3.data = rspOf m := by
    refine (Match.reg_eq hmB hm3 rfl hBsp).trans hsp2'
  have h12m : reg d2 .r12 = reg m .r12 :=
    (hsv .r12 rfl).trans (hkeepA .r12 (by simp))
  have h13m : reg d2 .r13 = reg m .rbx := (hsv .r13 rfl).trans h13A
  have h14m : reg d2 .r14 = reg m .r14 := (hsv .r14 rfl).trans (hkeepA .r14 (by simp))
  have hbpm : reg d2 .rbp = reg m .rbp := (hsv .rbp rfl).trans (hkeepA .rbp (by simp))
  have hbx3 : reg s3.data .rbx = reg m .rbx + 1#64 := by
    refine (hm3.regs .rbx _ hBbx).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact congrArg (· + _) h13m
  have hhead : HeadOk s3.data st u U 0 := by
    refine ⟨by decide, hm3.regs .rax _ hBax, ?_, hm3.regs .rdx _ hBdx, ?_, ?_, ?_⟩
    · refine (hm3.regs .rcx _ hBcx).trans ?_
      exact h12m.trans h12
    · exact ((hkeepB .r12 (by simp)).trans h12m).trans h12
    · exact ((hkeepB .r14 (by simp)).trans h14m).trans h14
    · exact ⟨fun i hi ↦ by rw [hsame3]; exact hk2 _ (hstM i hi), hstNw, huNw, hap,
        fun j hj ↦ (hU2 j hj).congr fun t _ ↦ hsame3 _, fun j hj ↦ absurd hj (by omega)⟩
  /- 4. χ. -/
  obtain ⟨d3, pc3⟩ := s3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  refine (head_step hp hhead).bind fun s4 ⟨hpc4, hin4, hf4⟩ ↦ ?_
  obtain ⟨d4, pc4⟩ := s4
  simp only at hpc4
  subst hpc4
  refine (chi_loop hp 1599 (by omega) hin4).bind fun s5 ⟨hpc5, hchi5, hf5⟩ ↦ ?_
  have hf35 := hf4.trans hf5
  obtain ⟨d5, pc5⟩ := s5
  simp only at hpc5
  subst hpc5
  /- 5. ι. -/
  have h13r : reg d5 .r13 = BitVec.ofNat 64 (reg m .rbx).toNat := by
    rw [hf35.2.1 .r13 (by simp [chiRegs]), hkeepB .r13 (by simp), h13m, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  refine (iota_entry hp hr24 h13r).bind fun s6 ⟨hpc6, hax6, hcx6, hmem6, hkeep6, hdf6⟩ ↦ ?_
  obtain ⟨d6, pc6⟩ := s6
  simp only at hpc6
  subst hpc6
  let C : Buf := ProverAsm.Model.KeccakGkr.Witness.chi U (bufOf m.dmem st)
  have hs6 : SameOutside m.dmem d6.dmem (W0 st u (rspOf m)) := fun p hp' ↦ by
    rw [hmem6, hf35.1 p (fun h ↦ hp' (W0_of_st h)), hsame3, hs2 p hp']
  have hk6 : Kept m.dmem d6.dmem := fun p hp' ↦ by
    rw [hmem6]
    exact hf35.2.2.1 _ (by rw [hsame3]; exact hk2 p hp')
  have hsp6 : rspOf d6 = rspOf m :=
    ((hkeep6 .rsp (by simp [iotaRegs])).trans (hf35.2.1 .rsp (by simp [chiRegs]))).trans hsp3
  -- The frame's first word: the state's address.
  have hfr0 : WordBytes m.dmem (rspOf m) st := by
    have := frame_bytes hF (o := 0) (by decide)
    rwa [hst, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hfrNw : NoWrap (rspOf m) 8 := by unfold NoWrap; omega
  -- The round constant.
  obtain ⟨hrby, hrnw, hral, hrnot⟩ := hrct
  have hrcl : rcBytes.length = 192 := by decide +kernel
  have hrAddr : rcWordAddr (reg m .rbx).toNat =
      (Kraken.label! rcLabel).toBitVec +
        BitVec.ofNat 64 (8 * ((reg m .rbx).toNat - 1)) := rfl
  have hrnw' : (Kraken.label! rcLabel).toBitVec.toNat + 192 ≤ 2 ^ 64 := by
    have := hrnw
    unfold NoWrap at this
    rwa [hrcl] at this
  have hrNw : NoWrap (rcWordAddr (reg m .rbx).toNat) 8 := by
    unfold NoWrap
    rw [hrAddr, toNat_add_ofNat _ _ (by omega)]
    omega
  have hrcAddr : ∀ i, rcWordAddr (reg m .rbx).toNat + BitVec.ofNat 64 i =
      (Kraken.label! rcLabel).toBitVec +
        BitVec.ofNat 64 (8 * ((reg m .rbx).toNat - 1) + i) := fun i ↦ by
    rw [hrAddr, addr_add]
  have hio : IotaOk d6 st (rspOf m) (reg m .rbx).toNat 0 C := by
    refine ⟨by decide, hr1, hr24, hax6, hcx6, (hkeep6 .r13 (by simp [iotaRegs])).trans h13r, hsp6,
      hfr0.congr fun t ht ↦ hs6 _ (hfrW t (by omega)), hfrNw, fun t ht ↦ ?_, hrNw,
      fun i hi ↦ hk6 _ (hstM i hi), hstNw,
      apart_symm (apart_of_not_inRange (by decide) (by decide) hfrNw hstNw fun i hi h ↦
        (hFB _ (hfrFB i (by omega))).1 h),
      apart_symm (apart_of_not_inRange (by decide) (by decide) hrNw hstNw fun i hi h ↦
        hrnot (8 * ((reg m .rbx).toNat - 1) + i) (by rw [hrcl]; omega)
          (.inl (by rwa [hrcAddr] at h))), fun j hj ↦ ?_⟩
    · have hi : 8 * ((reg m .rbx).toNat - 1) + t < rcBytes.length := by rw [hrcl]; omega
      rw [hrcAddr, hs6 _ (htW (t := (rcLabel, rcBytes))
        ⟨hrby, hrnw, hral, hrnot⟩ _ hi), hrby _ hi]
      exact congrArg some (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
        (rcBytes_word (by omega) ht)))
    · have e : iotaPart (reg m .rbx).toNat 0 C j = chiWord U j := by
        simp only [iotaPart, Nat.not_lt_zero, false_and, ↓reduceIte]
        exact chi_eq_chiWord _ _ hj
      rw [e]
      exact (hchi5.done j hj).congr fun t _ ↦ by rw [hmem6]
  refine (iota_loop hp 64 (a := 0) (by omega) hio).mono fun s7 ⟨hpc7, hio7, hf7⟩ ↦ .inl ⟨hpc7, ?_⟩
  have hkeepI : ∀ r, r ∉ chiRegs → r ∉ iotaRegs → reg s7.data r = reg d3 r := fun r h1 h2 ↦
    ((hf7.2.1 r h2).trans (hkeep6 r h2)).trans (hf35.2.1 r h1)
  simp only [RoundPost, hst, hu]
  refine ⟨hio7.rsp, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj ↦ wordAt_of_wordBytes ?_,
    fun j hj ↦ wordAt_of_wordBytes ?_, fun p hp' ↦ (hf7.1 p fun h ↦ hp' (W0_of_st h)).trans (hs6 p hp'),
    fun p hp' ↦ hf7.2.2.1 _ (hk6 p hp')⟩
  · exact ((hkeepI .rbp (by simp [chiRegs]) (by simp [iotaRegs])).trans
      (hkeepB .rbp (by simp))).trans hbpm
  · exact ((hkeepI .r12 (by simp [chiRegs]) (by simp [iotaRegs])).trans
      (hkeepB .r12 (by simp))).trans h12m
  · exact (((hkeepI .r14 (by simp [chiRegs]) (by simp [iotaRegs])).trans
      (hkeepB .r14 (by simp))).trans h14m).trans h14
  · rw [hio7.r13, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (hkeepI .rbx (by simp [chiRegs]) (by simp [iotaRegs])).trans hbx3
  · rw [hf7.2.2.2, hdf6, hf35.2.2.2, hm3.df]
    exact hdf2
  · refine (hU2 j hj).congr fun t ht ↦ ?_
    have hn : ¬ InRange st 102400 (u + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t) := by
      rw [addr_add]
      exact not_inRange_apart hap hstNw huNw (by omega)
    rw [hf7.1 _ hn, hmem6, hf35.1 _ hn, hsame3]
  · rw [← iotaPart_64]
    exact hio7.words j hj

end

end ProverAsm.Witness.X64.Tramp.Round
