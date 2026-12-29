module

public import ProverAsm.Layout.X64.Build.Size.Walks
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.LinSound

/-!
# `Witness::committed_size` inlined into `cpu::prove_execution`: its states

- `SizePre`: the state at 2658. The slice of the layout's placements is `len` entries of 24 bytes at `p`.
- `Keep`: what every state of the fragment has of the first: RSP, the callee-saved registers, the direction flag and
  all memory but the 32 bytes at `192(%rsp)`. This is also the fragment's result (`Spec.lean`).
- `cut_match`, `cut_wf`: a state with `Keep` is a cut's.
-/

namespace ProverAsm.Layout.X64.Committed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open NativeRustcX64.Sym.Lin (and_apply)
open ProverAsm.Runtime (WordAt)
open ProverAsm.Statement.Commit.X64 (frameAt)

@[expose] public section

/-- The constants that the fragment reads: the permutation, the shift counts' mask and the shifted ones. -/
def sizeConsts : List (Label × List UInt8) :=
  [(".LCPI325_2", [0, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]), (".LCPI325_3", [63, 0, 0, 0, 0, 0, 0, 0]),
    (".LCPI325_4", [1, 0, 0, 0, 0, 0, 0, 0])]

/-- **The state at 2658**: the frame's 2888 bytes are data memory; the layout's placements, `len` entries at `p`, are
data memory and off the frame; the public input's address `w` is at `472(%rsp)`; the constants are at their labels and
off the frame. -/
structure SizePre [Kraken.Labels] (p : BitVec 64) (len : Nat) (w : BitVec 64) (m : MachineData) : Prop where
  noWrap : NoWrap (rspOf m) 2888
  frame : Mapped m.dmem (rspOf m) 2888
  ptrW : WordAt m.dmem (frameAt m 1976) 8 p.toNat
  lenW : WordAt m.dmem (frameAt m 1984) 8 len
  inputW : WordAt m.dmem (frameAt m 472) 8 w.toNat
  itemsNoWrap : NoWrap p (24 * len)
  items : Mapped m.dmem p (24 * len)
  itemsApart : Apart p (24 * len) (rspOf m) 2888
  consts : ∀ c ∈ sizeConsts, BytesAt m.dmem (Kraken.label! c.1).toBitVec c.2 ∧
    NoWrap (Kraken.label! c.1).toBitVec c.2.length ∧ Apart (Kraken.label! c.1).toBitVec c.2.length (rspOf m) 2888
  align : (Kraken.label! ".LCPI325_2").toBitVec.toNat % 16 = 0

/-- **What the fragment keeps.** -/
structure Keep (m d : MachineData) : Prop where
  df : d.df = m.df
  rsp : rspOf d = rspOf m
  saved : Saved m d
  same : SameOutside m.dmem d.dmem (InRange (frameAt m 192) 32)

theorem Keep.refl (m : MachineData) : Keep m m := ⟨rfl, rfl, ⟨fun _ _ => rfl, fun _ h => h⟩, fun _ _ => rfl⟩

/-- The ghosts at a cut: the registers, the regions' bases, and the three words of the start. -/
def gD [Kraken.Labels] (d : MachineData) (cb p : BitVec 64) (len : Nat) (w : BitVec 64) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG d 0 j else
  match j with
  | 18 => rspOf d
  | 19 => cb
  | 20 => (Kraken.label! ".LCPI325_2").toBitVec
  | 21 => (Kraken.label! ".LCPI325_3").toBitVec
  | 22 => (Kraken.label! ".LCPI325_4").toBitVec
  | 23 => p
  | 24 => BitVec.ofNat 64 len
  | 25 => w
  | _ => 0

section
variable [Host] {m d : MachineData} {cb p w : BitVec 64} {len : Nat}

theorem gD_reg (r : Reg64) : gD d cb p len w r.idx = reg d r := by
  unfold gD
  rw [ite_eq_left (by cases r <;> decide)]
  exact fixedG_reg d 0 r

/-- A register that is its own ghost, at a cut. -/
theorem cut_reg {k i n : Nat} {rp : List (Reg64 × Sym)} {vs : List (RegMm × List Sym)} {ws : List Write} (r : Reg64) :
    (Sym.var r.idx).eval ((cN i n rp vs ws).envAt k (gD d cb p len w) d) = reg d r := gD_reg r

/-- A byte of the frame, by its address. -/
theorem frame_addr (h : SizePre p len w m) {o : Nat} (ho : o < 2888) : (frameAt m o).toNat = (rspOf m).toNat + o := by
  have hn := h.noWrap
  unfold NoWrap at hn
  show (rspOf m + BitVec.ofNat 64 o).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The bytes that the fragment writes are in the frame. -/
theorem slot_addr (h : SizePre p len w m) {q : BitVec 64} (hq : InRange (frameAt m 192) 32 q) :
    (rspOf m).toNat + 192 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 224 := by
  have hn := h.noWrap
  have h1 := frame_addr h (o := 192) (by decide)
  unfold NoWrap at hn
  rw [NativeRustcX64.Sym.inRange_iff (by omega), h1] at hq
  omega

/-- A region off the frame has its bytes in every state of the fragment. -/
theorem Keep.far (hK : Keep m d) (h : SizePre p len w m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (ha : Apart a n (rspOf m) 2888) {i : Nat} (hi : i < n) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
  hK.same _ fun hq => by
    have h1 := slot_addr h hq
    unfold NoWrap at hn
    unfold Apart at ha
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega

/-- A word of the frame off the slot. -/
theorem Keep.word (hK : Keep m d) (h : SizePre p len w m) {o v : Nat} (ho : o + 8 ≤ 2888)
    (hoff : o + 8 ≤ 192 ∨ 224 ≤ o) (hw : WordAt m.dmem (frameAt m o) 8 v) {i : Nat} (hi : i < 8) :
    d.dmem.get? (rspOf d + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := by
  have he : rspOf d + BitVec.ofNat 64 (o + i) = frameAt m o + BitVec.ofNat 64 i := by
    rw [hK.rsp, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have ha := frame_addr h (o := o + i) (by omega)
  rw [he, hK.same _ fun hq => ?_, hw.byte hi]
  · have hv : v < 2 ^ 64 := by
      have := ProverAsm.Runtime.wordOf_lt_pow m.dmem (frameAt m o) 8
      rw [hw.2] at this
      exact Nat.lt_of_lt_of_le this (by decide)
    have h256 : 2 ^ (8 * i) = 256 ^ i := Nat.pow_mul 2 8 i
    show _ = some (UInt8.ofNat _)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, h256]
  · have h1 := slot_addr h hq
    rw [show frameAt m o + BitVec.ofNat 64 i = frameAt m (o + i) by
      show rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i = rspOf m + BitVec.ofNat 64 (o + i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add], ha] at h1
    omega

/-- **A state of the fragment is a cut's**, when the registers that are not ghosts and the vector registers are. -/
theorem cut_match (h : SizePre p len w m) (hK : Keep m d) {k i n : Nat} {rp : List (Reg64 × Sym)}
    {vs : List (RegMm × List Sym)} {ws : List Write}
    (hrp : ∀ q ∈ rp, reg d q.1 = q.2.eval ((cN i n rp vs ws).envAt k (gD d cb p len w) d))
    (hvs : ∀ q ∈ vs, VecOk ((cN i n rp vs ws).envAt k (gD d cb p len w) d) q.2 (d.zmms.get512 q.1))
    (hws : ∀ q ∈ ws, ∀ i' < q.n, d.dmem.get? (((cN i n rp vs ws).envAt k (gD d cb p len w) d).base q.r +
      BitVec.ofNat 64 (q.off + i')) =
        some (byteOf (q.v.eval ((cN i n rp vs ws).envAt k (gD d cb p len w) d)) i')) :
    Match ((cN i n rp vs ws).envAt k (gD d cb p len w) d) (cN i n rp vs ws).S d := by
  refine Cut2.match_of (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => by cases hq) hvs
    (fun q hq => ?_)
  · rcases List.mem_append.mp hq with hq | hq
    · exact hrp q hq
    · have hq' := (List.mem_filter.mp hq).1
      rcases List.mem_cons.mp hq' with rfl | hq'
      · show rspOf d = rspOf d + BitVec.ofInt 64 0
        exact (BitVec.add_zero _).symm
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq'
        exact (gD_reg r).symm
  · rcases List.mem_append.mp hq with hq | hq
    · exact hws q hq
    · obtain ⟨hb, hn, ha⟩ := h.consts _ List.mem_cons_self
      intro i' hi'
      have hall : ∀ q ∈ ([⟨2, 0, 8, .lit (6 * 2 ^ 32)⟩, ⟨2, 8, 8, .lit 4⟩] : List Write), q.n = 8 ∧ q.r = 2 ∧
          ∃ v, q.v = .lit v ∧ q.off + 8 ≤ 16 ∧ ∀ i < 8,
            [0, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0][q.off + i]? = some (byteOf (BitVec.ofNat 64 v) i) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨rfl, rfl, _, rfl, by decide, by decide⟩
        · obtain rfl := List.mem_singleton.mp hq
          exact ⟨rfl, rfl, _, rfl, by decide, by decide⟩
      obtain ⟨h8, h2, v, hv, hoff, hbyte⟩ := hall q hq
      rw [h8] at hi'
      rw [h2, hv]
      show d.dmem.get? ((Kraken.label! ".LCPI325_2").toBitVec + BitVec.ofNat 64 (q.off + i')) = _
      have hlt : q.off + i' < 16 := by omega
      rw [hK.far h hn ha hlt, hb _ hlt, ← List.getElem?_eq_getElem hlt]
      exact hbyte i' hi'
  · simp only [cN, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  · simp only [cN, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 ((Kraken.label! ".LCPI325_2").toBitVec + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [and_apply, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := h.align
    omega

/-- **A cut's regions**: the frame, the part of the slice at entry `j`, the constants. -/
theorem cut_wf (h : SizePre p len w m) (hK : Keep m d) {k i n : Nat} {rp : List (Reg64 × Sym)}
    {vs : List (RegMm × List Sym)} {ws : List Write} {j : Nat} (hj : 24 * j + n ≤ 24 * len) :
    ((cN i n rp vs ws).envAt k (gD d (p + BitVec.ofNat 64 (24 * j)) p len w) d).WFRo := by
  have hn := h.noWrap
  have hin := h.itemsNoWrap
  have hia := h.itemsApart
  obtain ⟨b2, n2, a2⟩ := h.consts _ List.mem_cons_self
  obtain ⟨b3, n3, a3⟩ := h.consts _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨b4, n4, a4⟩ := h.consts _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hC : (p + BitVec.ofNat 64 (24 * j)).toNat = (p.toNat + 24 * j) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmap : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs → ∀ i' < bs.length,
      (d.dmem.get? (a + BitVec.ofNat 64 i')).isSome := fun hb i' hi' =>
    hK.saved.2 _ (by rw [hb i' hi']; rfl)
  have hr : ((cN i n rp vs ws).envAt k (gD d (p + BitVec.ofNat 64 (24 * j)) p len w) d).regions =
      [(rspOf d, 2888), (p + BitVec.ofNat 64 (24 * j), n), ((Kraken.label! ".LCPI325_2").toBitVec, 16),
        ((Kraken.label! ".LCPI325_3").toBitVec, 8), ((Kraken.label! ".LCPI325_4").toBitVec, 8)] := rfl
  rw [hK.rsp] at hr
  unfold NoWrap at hn hin n2 n3 n4
  unfold Apart at hia a2 a3 a4
  simp only [List.length_cons, List.length_nil] at n2 n3 n4 a2 a3 a4
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hro hne hb hb' => ?_⟩
  · rw [hr] at hb
    match r, hb with
    | 0, hb => cases hb; exact hn
    | 1, hb => cases hb; rw [hC]; omega
    | 2, hb => cases hb; exact n2
    | 3, hb => cases hb; exact n3
    | 4, hb => cases hb; exact n4
    | _ + 5, hb => cases hb
  · rw [hr] at hb
    match r, hb with
    | 0, hb => cases hb; exact fun i' hi' => hK.saved.2 _ (h.frame i' hi')
    | 1, hb =>
      cases hb
      intro i' hi'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hK.saved.2 _ (h.items _ (by omega))
    | 2, hb => cases hb; exact hmap b2
    | 3, hb => cases hb; exact hmap b3
    | 4, hb => cases hb; exact hmap b4
    | _ + 5, hb => cases hb
  · have hro : r ∉ [1, 2, 3, 4] := hro
    rw [hr] at hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hC]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; omega
    | 0, 4, hb, hb' => cases hb; cases hb'; omega
    | 0, _ + 5, _, hb' => cases hb'
    | 1, _, _, _ => exact absurd (by simp) hro
    | 2, _, _, _ => exact absurd (by simp) hro
    | 3, _, _, _ => exact absurd (by simp) hro
    | 4, _, _, _ => exact absurd (by simp) hro
    | _ + 5, _, hb, _ => cases hb

/-- **A leaf keeps what the fragment keeps.** -/
theorem keep_leaf (h : SizePre p len w m) (hK : Keep m d) {k i n : Nat} {rp : List (Reg64 × Sym)}
    {vs : List (RegMm × List Sym)} {ws : List Write} {S : SState} {d' : MachineData}
    (hwf : ((cN i n rp vs ws).envAt k (gD d cb p len w) d).WFRo)
    (hm : Match ((cN i n rp vs ws).envAt k (gD d cb p len w) d) S d') (hk : keepOk S = true)
    (hw : writesWithin S limS = true) : Keep m d' := by
  simp only [keepOk, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hk
  obtain ⟨hsp, h1, h2, h3, h4, h5, h6⟩ := hk
  have hreg : ∀ r : Reg64, S.reg r = some (.var r.idx) → reg d' r = reg d r := fun r hr =>
    (hm.regs _ _ hr).trans (gD_reg r)
  refine ⟨hm.df.trans hK.df, ?_, ⟨fun r hr => ?_, fun q hq => hm.kept_ro hwf q (hK.saved.2 q hq)⟩, fun q hq => ?_⟩
  · refine (hm.regs _ _ hsp).trans (Eq.trans ?_ hK.rsp)
    exact BitVec.add_zero _
  · refine Eq.trans ?_ (hK.saved.1 r hr)
    match r, hr with
    | .rbx, _ => exact hreg _ h1
    | .rbp, _ => exact hreg _ h2
    | .r12, _ => exact hreg _ h3
    | .r13, _ => exact hreg _ h4
    | .r14, _ => exact hreg _ h5
    | .r15, _ => exact hreg _ h6
  · refine (hm.sameOutside_within hwf hw q fun hx => hq ?_).trans (hK.same q hq)
    obtain ⟨lim, hl, b, sz, hb, h7, h8⟩ := hx
    obtain rfl := List.mem_singleton.mp hl
    have hb : some (rspOf d, 2888) = some (b, sz) := hb
    cases hb
    have hn := h.noWrap
    have h9 := frame_addr h (o := 192) (by decide)
    unfold NoWrap at hn
    simp only [hK.rsp] at h7 h8
    rw [NativeRustcX64.Sym.inRange_iff (by omega), h9]
    omega

/-- A vector register that a cut takes as it is. -/
theorem own_vec {env : Env} (r : RegMm) : VecOk env (ownV r).2 (env.zmms r) := by
  intro j hj
  have : j < 8 := by omega
  unfold ownV vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this]
  rfl

/-- The permutation's lanes have no ghost. -/
theorem perm_vec {env env' : Env} {x : BitVec 512} (hx : VecOk env permS x) : VecOk env' permS x := fun j hj =>
  (hx j hj).trans (match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl)

end

end

end ProverAsm.Layout.X64.Committed
