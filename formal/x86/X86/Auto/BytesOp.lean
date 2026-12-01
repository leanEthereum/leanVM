module

public import X86.Auto.BytesOpWalks
public import X86.Auto.BytesOpDefs
public import X86.Auto.BytesOpKit
public import X86.Pilot.ExecScalarsXorKit
public import X86.Pilot.IsaFromKit
public meta import X86.Auto.BytesOpWalks
public meta import X86.Sym

/-!
# `isa::bytes::op` by autoproof

The entry per case (`entry`: the tables' words and the case's tag and index known), each walk's leaves by their kind:
a `ret` leaf writing `Some` (`retSome`: the tag and enum bytes constant, the fields copied from the record, `copyOk2`)
or `None` (`retNone`), a stuck leaf refuted by its conditions. `spec` splits on the record's tag and index.
-/

namespace X86.Auto.BytesOp

open X86 X86.Sym X86.Cfg X86.Code.F.Bytes_op_53f63224 X86.Pilot.IsaFrom X86.Pilot.FvPModel

@[expose] public section

abbrev labs : List (Label × Nat) := [(jtL, 48), (anonL, 3)]

/-- The bytes from 4 the result copies from the record: tag 2's immediates, tag 5's eight words. -/
def nCp (t : Nat) : Nat := if t = 5 then 32 else if t = 2 then 20 else 12

/-- Byte `t` of `v` when it is a constant below 256, through truncations and narrow merges. -/
def constByte : Sym → Nat → Option Nat
  | .lit c, 0 => if c < 256 then some c else none
  | .un .trunc w x, t => if t < w.bytes then constByte x t else none
  | .bin .merge w x y, t => if t < w.bytes then constByte y t else constByte x t
  | _, _ => none

/-- The byte at `o` of region 2 is the constant `c`. -/
def byteIs (S : SState) (o c : Nat) : Bool := match findWrite 2 o S.mem with
  | some (v, t) => constByte v t == some c
  | none => false

/-- The byte at `o` of region 2 is a narrow register's low byte set to the flag `c ? 1 : 0` (`SETcc`). -/
def flagIs (S : SState) (o : Nat) (c : SBool) : Bool := match findWrite 2 o S.mem with
  | some (.un .trunc .W8 (.bin .merge .W8 _ (.ite c' (.lit 1) (.lit 0))), 0) => c' == c
  | _ => false

section
variable [Labels] {env : Env}

theorem constByte_eval : ∀ {v : Sym} {t c : Nat}, constByte v t = some c → byteOf (v.eval env) t = UInt8.ofNat c
  | .lit c', 0, c, h => by
    simp only [constByte] at h
    split at h
    · rename_i hc
      cases h
      unfold byteOf
      simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    · cases h
  | .un op w x, t, c, h => by
    cases op with
    | trunc =>
      simp only [constByte] at h
      split at h
      · rename_i ht
        rw [← constByte_eval h]
        exact byteOf_trunc _ _ ht
      · cases h
    | _ => simp [constByte] at h
  | .bin op w x y, t, c, h => by
    cases op with
    | merge =>
      simp only [constByte] at h
      split at h
      · rename_i ht
        rw [← constByte_eval h]
        exact byteOf_merge_lo _ _ _ ht
      · rename_i ht
        rw [← constByte_eval h]
        exact byteOf_merge_hi _ _ _ ht
    | _ => simp [constByte] at h
  | .lit _, _ + 1, _, h | .reg _, _, _, h | .var _, _, _, h | .ptr _ _, _, _, h | .label _, _, _, h
  | .gotSlot _, _, _, h | .load _ _ _, _, _, h | .loadx _ _ _ _, _, _, h | .retAddr, _, _, h
  | .tern _ _ _ _ _, _, _, h | .vlane _ _, _, _, h | .ite _ _ _, _, _, h => by simp [constByte] at h

end

theorem byteAt_of {d : DataMem} {a : BitVec 64} {o : Nat} {b : UInt8} (h : d.get? (a + BitVec.ofNat 64 o) = some b) :
    byteAt d a o = b.toNat := by
  unfold byteAt wordN
  rw [loadInt_of_get? _ _ 1 (fun _ => b) (fun i hi => by
    rw [show i = 0 by omega, BitVec.add_zero]; exact h), Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]
  have := b.toNat_lt
  simp [Nat.ofBytes]

theorem cmpU_ult32 (a b : Nat) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a % 4294967296 < b % 4294967296) := by
  simp only [CmpOp.apply, low, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]

theorem cmpU_eq32 (a b : Nat) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a % 4294967296 = b % 4294967296) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : a % 4294967296 = b % 4294967296
  · have : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.setWidth 32 (BitVec.ofNat 64 b) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]
      exact h
    simp [this, h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)] at this
    exact h this

theorem cmpU_ult64 (a b : Nat) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      decide (a % 18446744073709551616 < b % 18446744073709551616) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  rfl

theorem cmpU_eq64 (a b : Nat) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      decide (a % 18446744073709551616 = b % 18446744073709551616) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a % 18446744073709551616 = b % 18446744073709551616
  · have : BitVec.ofNat 64 a = BitVec.ofNat 64 b := BitVec.eq_of_toNat_eq (by simpa using h)
    simp [this, h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    exact h (by simpa using congrArg BitVec.toNat e)

theorem cmp32_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : a = b
  · subst h
    simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

section
variable [XHostV] {k : Nat} {m : MachineData}

abbrev E (k : Nat) (m : MachineData) (t : Nat) (v : Option Nat) : Env := (cE t v).envAt k (entryG m 32 labs) m

theorem regsE (t : Nat) (v : Option Nat) :
    (E k m t v).regions = [(F m, 40), (wP m, 48), (outP m, 40), (jtT, 48), (anonT, 3)] := rfl

omit [XHostV] in
theorem wl_get {j : Nat} (hj : j < 12) : (wl m).getD j 0 = u32At m.dmem (wP m) (4 * j) := by
  unfold wl
  simp [hj]

theorem u32_lt (hpre : Pre m) {o : Nat} (ho : o + 4 ≤ 48) : u32At m.dmem (wP m) o < 2 ^ 32 :=
  X86.Pilot.IsaFrom.wordN4_lt fun i hi => by rw [addr_add]; exact hpre.wMap _ (by omega)

/-- A load of the record's `u32` at `o`. -/
theorem ld4 (hpre : Pre m) {t : Nat} {v : Option Nat} {o : Nat} (ho : o + 4 ≤ 48) :
    (Sym.load 1 o 4).eval (E k m t v) = BitVec.ofNat 64 (u32At m.dmem (wP m) o) := by
  show (E k m t v).load 1 o 4 = _
  rw [show (E k m t v).load 1 o 4 = wordN m.dmem (wP m + BitVec.ofNat 64 o) 4 from load_eqN rfl hpre.wMap ho]
  unfold u32At
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHostV] in
theorem wordN_of_u32 {o x : Nat} (h : u32At m.dmem (wP m) o = x) :
    wordN m.dmem (wP m + BitVec.ofNat 64 o) 4 = BitVec.ofNat 64 x := by
  rw [← h]
  unfold u32At
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The entry in case `(t, v)`**, the case's tag and index read from the record. -/
theorem entry (hpre : Pre m) {t : Nat} {v : Option Nat}
    (htag : t < 6 → u32At m.dmem (wP m) 0 = t) (hv : ∀ x, v = some x → u32At m.dmem (wP m) (vOff t) = x) :
    At2H k m 32 [] (cE t v) (fun _ _ => True) (entryG m 32 labs) ⟨m, Host.addrOf k⟩ := by
  have hwf : (E k m t v).WF := by
    refine Env.wf_of ?_ ?_ <;> rw [regsE]
    · exact ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.wMap, hpre.wNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.jMap, hpre.jNw⟩,
        ⟨hpre.aMap, hpre.aNw⟩, trivial⟩
    · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))) <;>
        intro e he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      · rcases he with rfl | rfl | rfl | rfl
        · exact hpre.kw
        · exact hpre.ko
        · exact hpre.kj
        · exact hpre.ka
      · rcases he with rfl | rfl | rfl
        · exact hpre.wo
        · exact hpre.wj
        · exact hpre.wa
      · rcases he with rfl | rfl
        · exact hpre.oj
        · exact hpre.oa
      · subst he
        exact hpre.ja
  refine At2H.ofAt2 (At2.entry2 hwf ?_ (fun _ _ _ _ _ ho => nomatch ho) (fun _ ho => nomatch ho) trivial) rfl
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) List.Pairwise.nil
  intro w hw i hi
  simp only [lw, List.mem_append, List.mem_map, List.mem_range] at hw
  rcases hw with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hw) | hw
  · show m.dmem.get? (jtT + BitVec.ofNat 64 (8 * j + i)) = some (byteOf (Labels.label (tgtL j)).toBitVec i)
    rw [← addr_add]
    exact get_of_wordN (fun q hq => by rw [addr_add]; exact hpre.jMap _ (by omega)) (by decide) (hpre.jt j hj) hi
  · have hi0 : i = 0 := by simp only at hi; omega
    subst hi0
    show m.dmem.get? (anonT + BitVec.ofNat 64 (j + 0)) = some (byteOf (BitVec.ofNat 64 j) 0)
    rw [Nat.add_zero, hpre.an j (by simp; omega)]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl
  · split at hw
    · rename_i ht
      rw [List.mem_singleton] at hw
      subst hw
      show m.dmem.get? (wP m + BitVec.ofNat 64 (0 + i)) = some (byteOf (BitVec.ofNat 64 t) i)
      rw [← addr_add]
      exact get_of_wordN (fun q hq => by rw [addr_add]; exact hpre.wMap _ (by omega)) (by decide)
        (wordN_of_u32 (htag ht)) hi
    · exact absurd hw List.not_mem_nil
  · cases v with
    | none => exact absurd hw List.not_mem_nil
    | some x =>
      rw [List.mem_singleton] at hw
      subst hw
      show m.dmem.get? (wP m + BitVec.ofNat 64 (vOff t + i)) = some (byteOf (BitVec.ofNat 64 x) i)
      rw [← addr_add]
      exact get_of_wordN (fun q hq => by rw [addr_add]; exact hpre.wMap _ (by unfold vOff; split <;> omega))
        (by decide) (wordN_of_u32 (hv x rfl)) hi

/-! ## The leaves -/

/-- The footprint of a `ret` leaf: the result's bytes and the frame. -/
theorem frameOk {t : Nat} {v : Option Nat} {d' : DataMem}
    (h4 : SameOutside m.dmem d' (fun a => Foot m 32 [] ((cE t v).H k (entryG m 32 labs) m) a ∨
      ∃ r ∈ [2], ∃ b n, ((cE t v).regions (entryG m 32 labs))[r]? = some (b, n) ∧ InRange b n a)) :
    SameOutside m.dmem d' (fun a => InRange (outP m) 40 a ∨ InRange (F m) 32 a) :=
  h4.mono fun a h => by
    rcases h with (h | ⟨o, ho, _⟩ | ⟨o, ho, _⟩) | ⟨r, hr, b, n, hb, h⟩
    · exact .inr h
    · exact absurd ho List.not_mem_nil
    · exact absurd ho List.not_mem_nil
    · rw [List.mem_singleton] at hr
      subst hr
      have hb' : some (outP m, 40) = some (b, n) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact .inl h

/-- The byte at `o` of the result, constant. -/
theorem outByte {t : Nat} {v : Option Nat} {S : SState} {d' : MachineData} (hm : Match (E k m t v) S d')
    {o c : Nat} (ho : o < 40) (h : byteIs S o c = true) : byteAt d'.dmem (outP m) o = c % 256 := by
  unfold byteIs at h
  split at h
  · rename_i w q hf
    rw [byteAt_of (Match.byteW hm (b := outP m) (sz := 40) rfl ho hf),
      constByte_eval (env := E k m t v) (beq_iff_eq.mp h), UInt8.toNat_ofNat']
  · cases h

/-- The byte at `o` of the result, a flag. -/
theorem outFlag {t : Nat} {v : Option Nat} {S : SState} {d' : MachineData} (hm : Match (E k m t v) S d')
    {o : Nat} {c : SBool} (ho : o < 40) (h : flagIs S o c = true) :
    byteAt d'.dmem (outP m) o = if c.eval (E k m t v) then 1 else 0 := by
  unfold flagIs at h
  split at h
  · rename_i x c' hf
    rw [byteAt_of (Match.byteW hm (b := outP m) (sz := 40) rfl ho hf), beq_iff_eq.mp h]
    simp only [Sym.eval, UnOp.apply]
    rw [byteOf_trunc _ _ (by decide)]
    simp only [BinOp.apply]
    rw [byteOf_merge_lo _ _ _ (by decide)]
    split <;> rfl
  · cases h

/-- A load of the record's `u32` at `o`, as the environment reads it. -/
theorem ldW (hpre : Pre m) {t : Nat} {v : Option Nat} {o : Nat} (ho : o + 4 ≤ 48) :
    (E k m t v).load 1 o 4 = BitVec.ofNat 64 (u32At m.dmem (wP m) o) := ld4 hpre ho

theorem ld0 (hpre : Pre m) {t : Nat} {v : Option Nat} :
    (E k m t v).load 1 0 4 = BitVec.ofNat 64 (u32At m.dmem (wP m) 0) := ldW hpre (by decide)
theorem ld16 (hpre : Pre m) {t : Nat} {v : Option Nat} :
    (E k m t v).load 1 16 4 = BitVec.ofNat 64 (u32At m.dmem (wP m) 16) := ldW hpre (by decide)
theorem ld36 (hpre : Pre m) {t : Nat} {v : Option Nat} :
    (E k m t v).load 1 36 4 = BitVec.ofNat 64 (u32At m.dmem (wP m) 36) := ldW hpre (by decide)
theorem ld40 (hpre : Pre m) {t : Nat} {v : Option Nat} :
    (E k m t v).load 1 40 4 = BitVec.ofNat 64 (u32At m.dmem (wP m) 40) := ldW hpre (by decide)
theorem ld44 (hpre : Pre m) {t : Nat} {v : Option Nat} :
    (E k m t v).load 1 44 4 = BitVec.ofNat 64 (u32At m.dmem (wP m) 44) := ldW hpre (by decide)

/-- The record's `u32`s, bounded (the literal as `simp` normalizes it). -/
theorem ub (hpre : Pre m) (o : Nat) (ho : o + 4 ≤ 48 := by decide) : u32At m.dmem (wP m) o < 4294967296 :=
  u32_lt hpre ho

/-! ## The model's side -/

omit [XHostV] in
theorem u32_cp {d' : DataMem} {n : Nat}
    (hc : ∀ i < n, d'.get? (outP m + BitVec.ofNat 64 (4 + i)) =
      some ((m.dmem.get? (wP m + BitVec.ofNat 64 (4 + i))).getD 0))
    (hw : Mapped m.dmem (wP m) 48) {o len : Nat} (h1 : 4 ≤ o) (h2 : o + len ≤ 4 + n) (h48 : o + len ≤ 48) :
    wordN d' (outP m + BitVec.ofNat 64 o) len = wordN m.dmem (wP m + BitVec.ofNat 64 o) len :=
  wordN_of_bytes (fun i hi => by
    rw [addr_add, addr_add]
    have := hc (o - 4 + i) (by omega)
    rwa [show 4 + (o - 4 + i) = o + i by omega] at this) (fun i hi => by rw [addr_add]; exact hw _ (by omega))

/-- **`Some(op)` written**: the tag, the enum's index and flags, the fields copied from the record. -/
theorem someSem (hpre : Pre m) {d' : DataMem} {t : Nat} (htag : (wl m).getD 0 0 = t) (hok : opOk (wl m) = true)
    (h0 : byteAt d' (outP m) 0 = t)
    (h1 : t = 3 ∨ t = 5 → byteAt d' (outP m) 1 = (wl m).getD (if t = 3 then 4 else 11) 0)
    (h2 : t = 5 → (byteAt d' (outP m) 2 = 1 ↔ (wl m).getD 9 0 = 1) ∧ byteAt d' (outP m) 2 < 2 ∧
      (byteAt d' (outP m) 3 = 1 ↔ (wl m).getD 10 0 = 1) ∧ byteAt d' (outP m) 3 < 2)
    (hc : ∀ i < nCp t, d'.get? (outP m + BitVec.ofNat 64 (4 + i)) =
      some ((m.dmem.get? (wP m + BitVec.ofNat 64 (4 + i))).getD 0)) :
    OpOk d' (outP m) ∧ opAt d' (outP m) = opOfW (wl m) := by
  have u : ∀ o, 4 ≤ o → o + 4 ≤ 4 + nCp t → o + 4 ≤ 48 → u32At d' (outP m) o = u32At m.dmem (wP m) o :=
    fun o a b c => congrArg BitVec.toNat (u32_cp hc hpre.wMap a b c)
  have g : ∀ j, j < 12 → (wl m).getD j 0 = u32At m.dmem (wP m) (4 * j) := fun j hj => wl_get hj
  unfold opOk at hok
  rw [htag] at hok
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by
    rcases t with _ | _ | _ | _ | _ | _ | t
    all_goals first | omega | simp at hok
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨by omega, fun h => by omega, fun h => by omega⟩, ?_⟩
    simp only [opAt, opOfW, h0, htag]
    rw [u 4 (by decide) (by simp [nCp]) (by decide), u 8 (by decide) (by simp [nCp]) (by decide),
      u 12 (by decide) (by simp [nCp]) (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide)]
  · refine ⟨⟨by omega, fun h => by omega, fun h => by omega⟩, ?_⟩
    simp only [opAt, opOfW, h0, htag]
    rw [u 4 (by decide) (by simp [nCp]) (by decide), u 8 (by decide) (by simp [nCp]) (by decide),
      u 12 (by decide) (by simp [nCp]) (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide)]
  · refine ⟨⟨by omega, fun h => by omega, fun h => by omega⟩, ?_⟩
    simp only [opAt, opOfW, h0, htag]
    have w8 := u32_cp hc hpre.wMap (o := 8) (len := 8) (by decide) (by simp [nCp]) (by decide)
    have w16 := u32_cp hc hpre.wMap (o := 16) (len := 8) (by decide) (by simp [nCp]) (by decide)
    have m8 : Mapped m.dmem (wP m + BitVec.ofNat 64 8) 8 := fun i hi => by rw [addr_add]; exact hpre.wMap _ (by omega)
    have m16 : Mapped m.dmem (wP m + BitVec.ofNat 64 16) 8 := fun i hi => by
      rw [addr_add]; exact hpre.wMap _ (by omega)
    rw [u 4 (by decide) (by simp [nCp]) (by decide), show word d' (outP m + BitVec.ofNat 64 8) = _ from w8,
      show word d' (outP m + BitVec.ofNat 64 16) = _ from w16,
      show wordN m.dmem (wP m + BitVec.ofNat 64 8) 8 = word m.dmem (wP m + BitVec.ofNat 64 8) from rfl,
      show wordN m.dmem (wP m + BitVec.ofNat 64 16) 8 = word m.dmem (wP m + BitVec.ofNat 64 16) from rfl,
      X86.Pilot.ExecScalarsXorKit.word_halves m8, X86.Pilot.ExecScalarsXorKit.word_halves m16]
    simp only [X86.Pilot.ExecScalarsDec.at', addr_add]
    rw [g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide)]
    rfl
  · obtain e1 := h1 (.inl rfl)
    simp only [ite_true] at e1
    refine ⟨⟨by omega, fun _ => by rw [e1]; simpa using hok, fun h => by omega⟩, ?_⟩
    simp only [opAt, opOfW, h0, htag, e1]
    rw [u 4 (by decide) (by simp [nCp]) (by decide), u 8 (by decide) (by simp [nCp]) (by decide),
      u 12 (by decide) (by simp [nCp]) (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide)]
    rfl
  · refine ⟨⟨by omega, fun h => by omega, fun h => by omega⟩, ?_⟩
    simp only [opAt, opOfW, h0, htag]
    rw [u 4 (by decide) (by simp [nCp]) (by decide), u 8 (by decide) (by simp [nCp]) (by decide),
      u 12 (by decide) (by simp [nCp]) (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide)]
  · obtain e1 := h1 (.inr rfl)
    simp only [show (5 : Nat) ≠ 3 by decide, ite_false] at e1
    obtain ⟨f2, l2, f3, l3⟩ := h2 rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨⟨by omega, fun h => by omega, fun _ => ⟨by omega, l2, l3⟩⟩, ?_⟩
    simp only [opAt, opOfW, h0, htag, e1, decide_eq_decide.mpr f2, decide_eq_decide.mpr f3]
    rw [u 4 (by decide) (by simp [nCp]) (by decide), u 8 (by decide) (by simp [nCp]) (by decide),
      u 12 (by decide) (by simp [nCp]) (by decide), u 16 (by decide) (by simp [nCp]) (by decide),
      u 20 (by decide) (by simp [nCp]) (by decide), u 24 (by decide) (by simp [nCp]) (by decide),
      u 28 (by decide) (by simp [nCp]) (by decide), u 32 (by decide) (by simp [nCp]) (by decide),
      g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide), g 6 (by decide),
      g 7 (by decide), g 8 (by decide)]
    rfl


/-! ## The `ret` leaves -/

/-- **A `ret` leaf writing `Some`.** -/
theorem retSome (hpre : Pre m) {t : Nat} {v : Option Nat} {S : SState} {st' : MachineState}
    (hm : Match (E k m t v) S st'.data) (htag : (wl m).getD 0 0 = t) (hok : opOk (wl m) = true)
    (hb0 : byteIs S 0 t = true) (hcp : copyOk2 S.mem 2 4 1 4 (nCp t) = true)
    (h1 : t = 3 ∨ t = 5 → byteAt st'.data.dmem (outP m) 1 = (wl m).getD (if t = 3 then 4 else 11) 0)
    (h2 : t = 5 → (byteAt st'.data.dmem (outP m) 2 = 1 ↔ (wl m).getD 9 0 = 1) ∧ byteAt st'.data.dmem (outP m) 2 < 2 ∧
      (byteAt st'.data.dmem (outP m) 3 = 1 ↔ (wl m).getD 10 0 = 1) ∧ byteAt st'.data.dmem (outP m) 3 < 2)
    (hpc : st'.pc = X86.retOf m) (hsp : rspOf st'.data = rspOf m + 8#64) (h3 : Saved m st'.data)
    (h4 : SameOutside m.dmem st'.data.dmem (fun a => Foot m 32 [] ((cE t v).H k (entryG m 32 labs) m) a ∨
      ∃ r ∈ [2], ∃ b n, ((cE t v).regions (entryG m 32 labs))[r]? = some (b, n) ∧ InRange b n a)) :
    Ret m st' := by
  have ht : t < 6 := by
    unfold opOk at hok
    rw [htag] at hok
    rcases t with _ | _ | _ | _ | _ | _ | t
    all_goals first | omega | simp at hok
  refine ⟨hpc, hsp, fun _ => someSem hpre htag hok ?_ h1 h2 fun i hi => Match.copy2 hm hcp rfl
    (by unfold nCp; split <;> (try split) <;> omega) rfl hi, fun h => absurd (hok.symm.trans h) (by decide),
    frameOk h4, h3⟩
  rw [outByte hm (by decide) hb0]
  omega

/-- **A `ret` leaf writing `None`.** -/
theorem retNone {t : Nat} {v : Option Nat} {S : SState} {st' : MachineState}
    (hm : Match (E k m t v) S st'.data) (hbad : opOk (wl m) = false) (hb0 : byteIs S 0 255 = true)
    (hpc : st'.pc = X86.retOf m) (hsp : rspOf st'.data = rspOf m + 8#64) (h3 : Saved m st'.data)
    (h4 : SameOutside m.dmem st'.data.dmem (fun a => Foot m 32 [] ((cE t v).H k (entryG m 32 labs) m) a ∨
      ∃ r ∈ [2], ∃ b n, ((cE t v).regions (entryG m 32 labs))[r]? = some (b, n) ∧ InRange b n a)) :
    Ret m st' :=
  ⟨hpc, hsp, fun h => absurd (h.symm.trans hbad) (by decide), fun _ => outByte hm (by decide) hb0, frameOk h4, h3⟩

/-- A flag byte of the result: `w[j] == 1`. -/
theorem flagSem (hpre : Pre m) {t : Nat} {v : Option Nat} {S : SState} {d' : MachineData}
    (hm : Match (E k m t v) S d') {o j : Nat} (ho : o < 40) (hj : j < 12)
    (h : flagIs S o (.cmp .eq .W32 (.load 1 (4 * j) 4) (.lit 1)) = true) :
    (byteAt d'.dmem (outP m) o = 1 ↔ (wl m).getD j 0 = 1) ∧ byteAt d'.dmem (outP m) o < 2 := by
  have hce : (SBool.cmp .eq .W32 (.load 1 (4 * j) 4) (.lit 1)).eval (E k m t v) =
      decide (u32At m.dmem (wP m) (4 * j) = 1) := by
    show CmpOp.apply .eq .W32 ((E k m t v).load 1 (4 * j) 4) (BitVec.ofNat 64 1) = _
    rw [ldW hpre (by omega), cmp32_eq (u32_lt hpre (by omega)) (by decide)]
  rw [outFlag hm ho h, hce, wl_get hj]
  by_cases e : u32At m.dmem (wP m) (4 * j) = 1 <;> simp [e]

end

/-- The conditions of a leaf over the record's words, as numbers. -/
syntax "bo_hc" : tactic

macro_rules
  | `(tactic| bo_hc) => do
    let (hpre, hc) := (Lean.mkIdent `hpre, Lean.mkIdent `hc)
    `(tactic| (
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, ld0 $hpre, ld16 $hpre, ld36 $hpre, ld40 $hpre, ld44 $hpre,
        cmpU_ult32, cmpU_eq32, cmpU_ult64, cmpU_eq64] at $hc:ident
      simp at $hc:ident
      have := ub $hpre 0
      have := ub $hpre 16
      have := ub $hpre 36
      have := ub $hpre 40
      have := ub $hpre 44))

section
variable [XHostV] {k : Nat} {m : MachineData}

/-! ## The cases -/

omit [XHostV] in
theorem tag_u32 : (wl m).getD 0 0 = u32At m.dmem (wP m) 0 := wl_get (j := 0) (by decide)

/-- `retSome` for a tag without an enum or flags. -/
theorem retSome0 (hpre : Pre m) {t : Nat} {v : Option Nat} {S : SState} {st' : MachineState}
    (hm : Match (E k m t v) S st'.data) (htag : (wl m).getD 0 0 = t) (hok : opOk (wl m) = true)
    (ht : t ≠ 3 ∧ t ≠ 5) (hb0 : byteIs S 0 t = true) (hcp : copyOk2 S.mem 2 4 1 4 (nCp t) = true)
    (hpc : st'.pc = X86.retOf m) (hsp : rspOf st'.data = rspOf m + 8#64) (h3 : Saved m st'.data)
    (h4 : SameOutside m.dmem st'.data.dmem (fun a => Foot m 32 [] ((cE t v).H k (entryG m 32 labs) m) a ∨
      ∃ r ∈ [2], ∃ b n, ((cE t v).regions (entryG m 32 labs))[r]? = some (b, n) ∧ InRange b n a)) :
    Ret m st' :=
  retSome hpre hm htag hok hb0 hcp (fun h => by omega) (fun h => by omega) hpc hsp h3 h4

/-- **Tags 0, 1, 2, 4.** -/
theorem caseT (hp : Placed code k) (hpre : Pre m) {t : Nat} (ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4)
    (htag : (wl m).getD 0 0 = t) : Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have hu : u32At m.dmem (wP m) 0 = t := tag_u32.symm.trans htag
  have hok : opOk (wl m) = true := by unfold opOk; rw [htag]; rcases ht with rfl | rfl | rfl | rfl <;> rfl
  rcases ht with rfl | rfl | rfl | rfl
  · have hA := entry (k := k) hpre (t := 0) (v := none) (fun _ => hu) (fun _ h => nomatch h)
    refine hA.walk hp wT0 (by walk_ret) ?_
    auto_leaves
      (auto_retW hA [2]
       exact retSome0 hpre hm htag hok (by decide) (by decide +kernel) (by decide +kernel) h1 h2 h3 h4)
      (fail "no cut") (fail "no call")
  · have hA := entry (k := k) hpre (t := 1) (v := none) (fun _ => hu) (fun _ h => nomatch h)
    refine hA.walk hp wT1 (by walk_ret) ?_
    auto_leaves
      (auto_retW hA [2]
       exact retSome0 hpre hm htag hok (by decide) (by decide +kernel) (by decide +kernel) h1 h2 h3 h4)
      (fail "no cut") (fail "no call")
  · have hA := entry (k := k) hpre (t := 2) (v := none) (fun _ => hu) (fun _ h => nomatch h)
    refine hA.walk hp wT2 (by walk_ret) ?_
    auto_leaves
      (auto_retW hA [2]
       exact retSome0 hpre hm htag hok (by decide) (by decide +kernel) (by decide +kernel) h1 h2 h3 h4)
      (fail "no cut") (fail "no call")
  · have hA := entry (k := k) hpre (t := 4) (v := none) (fun _ => hu) (fun _ h => nomatch h)
    refine hA.walk hp wT4 (by walk_ret) ?_
    auto_leaves
      (auto_retW hA [2]
       exact retSome0 hpre hm htag hok (by decide) (by decide +kernel) (by decide +kernel) h1 h2 h3 h4)
      (fail "no cut") (fail "no call")

/-- The enum's byte read back: case `x` of the index. -/
theorem byte1 {t : Nat} {x j : Nat} {S : SState} {st' : MachineState} (hm : Match (E k m t (some x)) S st'.data)
    (hx : (wl m).getD j 0 = x) (hx3 : x < 3) (hb : byteIs S 1 x = true) :
    byteAt st'.data.dmem (outP m) 1 = (wl m).getD j 0 := by
  rw [outByte hm (by decide) hb]
  omega

/-- **Tag 3** (`Deref`): its mode below 3, else `None`. -/
theorem caseD (hp : Placed code k) (hpre : Pre m) (htag : (wl m).getD 0 0 = 3) :
    Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have hu : u32At m.dmem (wP m) 0 = 3 := tag_u32.symm.trans htag
  have g4 : (wl m).getD 4 0 = u32At m.dmem (wP m) 16 := wl_get (by decide)
  by_cases hv : (wl m).getD 4 0 < 3
  · have hok : opOk (wl m) = true := by unfold opOk; rw [htag]; simpa using hv
    have hx : ∀ x, (wl m).getD 4 0 = x → ∀ y, some x = some y → u32At m.dmem (wP m) (vOff 3) = y :=
      fun x hx y h => by cases h; rw [← hx, g4]; rfl
    rcases (show (wl m).getD 4 0 = 0 ∨ (wl m).getD 4 0 = 1 ∨ (wl m).getD 4 0 = 2 by omega) with e | e | e
    · have hA := entry (k := k) hpre (t := 3) (v := some 0) (fun _ => hu) (hx 0 e)
      refine hA.walk hp wD0 (by walk_ret) ?_
      auto_leaves
        (auto_retW hA [2]
         exact retSome hpre hm htag hok (by decide +kernel) (by decide +kernel)
           (fun _ => byte1 hm e (by decide) (by decide +kernel)) (fun h => by omega) h1 h2 h3 h4)
        (fail "no cut") (fail "no call")
    · have hA := entry (k := k) hpre (t := 3) (v := some 1) (fun _ => hu) (hx 1 e)
      refine hA.walk hp wD1 (by walk_ret) ?_
      auto_leaves
        (auto_retW hA [2]
         exact retSome hpre hm htag hok (by decide +kernel) (by decide +kernel)
           (fun _ => byte1 hm e (by decide) (by decide +kernel)) (fun h => by omega) h1 h2 h3 h4)
        (fail "no cut") (fail "no call")
    · have hA := entry (k := k) hpre (t := 3) (v := some 2) (fun _ => hu) (hx 2 e)
      refine hA.walk hp wD2 (by walk_ret) ?_
      auto_leaves
        (auto_retW hA [2]
         exact retSome hpre hm htag hok (by decide +kernel) (by decide +kernel)
           (fun _ => byte1 hm e (by decide) (by decide +kernel)) (fun h => by omega) h1 h2 h3 h4)
        (fail "no cut") (fail "no call")
  · have hbad : opOk (wl m) = false := by unfold opOk; rw [htag]; simpa using hv
    have hA := entry (k := k) hpre (t := 3) (v := none) (fun _ => hu) (fun _ h => nomatch h)
    refine hA.walk hp wDn (by walk_ret) ?_
    auto_leaves
      (auto_retW hA [2]
       exact retNone hm hbad (by decide +kernel) h1 h2 h3 h4)
      (fail "no cut") (fail "no call")
      (exact leafNo fun hc => by bo_hc; omega)

/-- The flags' bytes of a `Keccak`. -/
theorem flags {x : Nat} {S : SState} {st' : MachineState} (hpre : Pre m) (hm : Match (E k m 5 (some x)) S st'.data)
    (h2 : flagIs S 2 (.cmp .eq .W32 (.load 1 (4 * 9) 4) (.lit 1)) = true)
    (h3 : flagIs S 3 (.cmp .eq .W32 (.load 1 (4 * 10) 4) (.lit 1)) = true) :
    (byteAt st'.data.dmem (outP m) 2 = 1 ↔ (wl m).getD 9 0 = 1) ∧ byteAt st'.data.dmem (outP m) 2 < 2 ∧
      (byteAt st'.data.dmem (outP m) 3 = 1 ↔ (wl m).getD 10 0 = 1) ∧ byteAt st'.data.dmem (outP m) 3 < 2 :=
  let ⟨a, b⟩ := flagSem hpre hm (by decide) (by decide) h2
  let ⟨c, d⟩ := flagSem hpre hm (by decide) (by decide) h3
  ⟨a, b, c, d⟩

/-- **Tag 5** (`Keccak`): its flags below 2 and output cells below 3, else `None`. -/
theorem caseK (hp : Placed code k) (hpre : Pre m) (htag : (wl m).getD 0 0 = 5) :
    Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have hu : u32At m.dmem (wP m) 0 = 5 := tag_u32.symm.trans htag
  have g9 : (wl m).getD 9 0 = u32At m.dmem (wP m) 36 := wl_get (by decide)
  have g10 : (wl m).getD 10 0 = u32At m.dmem (wP m) 40 := wl_get (by decide)
  have g11 : (wl m).getD 11 0 = u32At m.dmem (wP m) 44 := wl_get (by decide)
  by_cases hv : (wl m).getD 11 0 < 3
  · have hx : ∀ x, (wl m).getD 11 0 = x → ∀ y, some x = some y → u32At m.dmem (wP m) (vOff 5) = y :=
      fun x hx y h => by cases h; rw [← hx, g11]; rfl
    rcases (show (wl m).getD 11 0 = 0 ∨ (wl m).getD 11 0 = 1 ∨ (wl m).getD 11 0 = 2 by omega) with e | e | e
    · have hA := entry (k := k) hpre (t := 5) (v := some 0) (fun _ => hu) (hx 0 e)
      refine hA.walk hp wK0 (by walk_ret) ?_
      auto_leaves
        (auto_retW hA [2]
         first
         | exact retSome hpre hm htag (by bo_hc; unfold opOk; rw [htag]; simp only [g9, g10, g11]; simp; omega)
             (by decide +kernel) (by decide +kernel) (fun _ => byte1 hm e (by decide) (by decide +kernel))
             (fun _ => flags hpre hm (by decide +kernel) (by decide +kernel)) h1 h2 h3 h4
         | exact retNone hm (by bo_hc; unfold opOk; rw [htag]; simp only [g9, g10, g11]; simp; omega)
             (by decide +kernel) h1 h2 h3 h4)
        (fail "no cut") (fail "no call")
    · have hA := entry (k := k) hpre (t := 5) (v := some 1) (fun _ => hu) (hx 1 e)
      refine hA.walk hp wK1 (by walk_ret) ?_
      auto_leaves
        (auto_retW hA [2]
         first
         | exact retSome hpre hm htag (by bo_hc; unfold opOk; rw [htag]; simp only [g9, g10, g11]; simp; omega)
             (by decide +kernel) (by decide +kernel) (fun _ => byte1 hm e (by decide) (by decide +kernel))
             (fun _ => flags hpre hm (by decide +kernel) (by decide +kernel)) h1 h2 h3 h4
         | exact retNone hm (by bo_hc; unfold opOk; rw [htag]; simp only [g9, g10, g11]; simp; omega)
             (by decide +kernel) h1 h2 h3 h4)
        (fail "no cut") (fail "no call")
    · have hA := entry (k := k) hpre (t := 5) (v := some 2) (fun _ => hu) (hx 2 e)
      refine hA.walk hp wK2 (by walk_ret) ?_
      auto_leaves
        (auto_retW hA [2]
         first
         | exact retSome hpre hm htag (by bo_hc; unfold opOk; rw [htag]; simp only [g9, g10, g11]; simp; omega)
             (by decide +kernel) (by decide +kernel) (fun _ => byte1 hm e (by decide) (by decide +kernel))
             (fun _ => flags hpre hm (by decide +kernel) (by decide +kernel)) h1 h2 h3 h4
         | exact retNone hm (by bo_hc; unfold opOk; rw [htag]; simp only [g9, g10, g11]; simp; omega)
             (by decide +kernel) h1 h2 h3 h4)
        (fail "no cut") (fail "no call")
  · have hbad : opOk (wl m) = false := by unfold opOk; rw [htag]; simp only [g9, g10, g11]; simp; omega
    have hA := entry (k := k) hpre (t := 5) (v := none) (fun _ => hu) (fun _ h => nomatch h)
    refine hA.walk hp wKn (by walk_ret) ?_
    auto_leaves
      (auto_retW hA [2]
       exact retNone hm hbad (by decide +kernel) h1 h2 h3 h4)
      (fail "no cut") (fail "no call")
      (exact leafNo fun hc => by bo_hc; omega)

/-- **An unknown tag**: `None`. -/
theorem caseX (hp : Placed code k) (hpre : Pre m) (h6 : 6 ≤ (wl m).getD 0 0) :
    Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have hu : (wl m).getD 0 0 = u32At m.dmem (wP m) 0 := tag_u32
  have hbad : opOk (wl m) = false := by
    unfold opOk
    split <;> first | rfl | omega
  have hA := entry (k := k) hpre (t := 6) (v := none) (fun h => absurd h (by decide)) (fun _ h => nomatch h)
  refine hA.walk hp wX (by walk_ret) ?_
  auto_leaves
    (auto_retW hA [2]
     exact retNone hm hbad (by decide +kernel) h1 h2 h3 h4)
    (fail "no cut") (fail "no call")
    (exact leafNo fun hc => by bo_hc; omega)

/-- **The contract**: placed anywhere, `op(w)` is `Some(opOfW w)` when `opOk w`, else `None`. -/
theorem spec (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := fun m hpre => by
  by_cases h6 : (wl m).getD 0 0 < 6
  · rcases (show (wl m).getD 0 0 = 0 ∨ (wl m).getD 0 0 = 1 ∨ (wl m).getD 0 0 = 2 ∨ (wl m).getD 0 0 = 3 ∨
      (wl m).getD 0 0 = 4 ∨ (wl m).getD 0 0 = 5 by omega) with e | e | e | e | e | e
    · exact caseT hp hpre (.inl rfl) e
    · exact caseT hp hpre (.inr (.inl rfl)) e
    · exact caseT hp hpre (.inr (.inr (.inl rfl))) e
    · exact caseD hp hpre e
    · exact caseT hp hpre (.inr (.inr (.inr rfl))) e
    · exact caseK hp hpre e
  · exact caseX hp hpre (by omega)

end

end

end X86.Auto.BytesOp
