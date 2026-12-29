module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentHalfIn
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the key going up written into the half

With the half's keys from the index `j` a slot on (`ui0`) the code writes the key going up's header at slot `j`,
then moves the values from `j` on a slot on (`memmove`, on to `ui1`); writes its value, then moves the edges from
`j + 1` on an edge on (`memmove`, on to `ui2`); on to the new edge (`ui4`). With the key at the half's end (`ui3`)
it writes the header and the value, on to `ui4`. `half_gap`, `half_egap` and `half_rest` keep the half's slots
across writes to other bytes of the half.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote base_of)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The states -/

/-- `ui1`: the slot (151), the edges' size (156), the index below the length. -/
abbrev EU1 : HFacts := fun H j g' =>
  HG H j g' ∧ g' 151 = off H.addr (8 + 24 * j) ∧ g' 156 = BitVec.ofNat 64 (8 * (H.keys.length - j)) ∧
    j < H.keys.length

/-- `ui2`: the half's ghosts. -/
abbrev EU2 : HFacts := fun H j g' => HG H j g'

/-- `ui4`: the new edge's slot (162), the length word (163), the parent (164). -/
abbrev EU4 : HFacts := fun H j g' =>
  HG H j g' ∧ g' 162 = off H.addr (552 + 8 * j) ∧ g' 163 = off H.addr 538 ∧ g' 164 = g' 100

/-- The ghosts `ui2`, `ui3 → ui4` set: the new edge's slot, the length word, the parent. -/
abbrev σUi4 : List (Nat × Sym) :=
  [(162, .bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64 (.var 132) (.lit 8))) (.lit 552)),
    (163, .bin .add .W64 (.var 152) (.lit 538)), (164, .var 100)]

/-- The ghost `ui0 → ui1` sets: the slot. -/
abbrev σUi1 : List (Nat × Sym) :=
  [(151, .bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64 (.var 153) (.lit 8))) (.lit 8))]

/-- The frame word and the key's header `ui0`'s leaf writes. -/
abbrev limU0 : List (Nat × Nat × Nat) := [(0, 0, 8), (6, 16, 24), (6, 8, 16), (6, 0, 8)]

/-- The frame word and the key's value `ui1`'s leaf writes. -/
abbrev limU1 : List (Nat × Nat × Nat) := [(0, 0, 8), (6, 280, 288), (6, 272, 280), (6, 264, 272)]

/-! ## Bytes of the half -/

/-- A byte at `a` plus a small offset is that offset's. -/
theorem off_inj {a : BitVec 64} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y) : x = y := by
  have h2 : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by simpa using h
  have := congrArg BitVec.toNat h2
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- A byte of a range of a block is the block's at an offset in the range. -/
theorem inRange_at {a q : BitVec 64} {o n : Nat} (hnw : NoWrap a 640) (ho : o < 640) (hon : o + n ≤ 640)
    (h : InRange (off a o) n q) : ∃ y < 640, (o ≤ y ∧ y < o + n) ∧ q = a + BitVec.ofNat 64 y := by
  rw [inRange_off_iff hnw ho hon] at h
  unfold NoWrap at hnw
  refine ⟨q.toNat - a.toNat, by omega, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A leaf's bytes in a slot region** (region `r` at the slot `j` of the node at `a`): at the offsets in the
slot of the ranges `lo` to `hi` or `lo'` to `hi'` the writes keep to. -/
theorem slot_lim [Kraken.Labels] {env : Env} {a s : BitVec 64} {j r : Nat} (hnw : NoWrap a 640) (hj : j ≤ 6)
    (hs : s = off a (8 + 24 * j)) (hb : env.regions[r]? = some (s, 288)) {lo hi lo' hi' : Nat} (hh : hi ≤ 288)
    (hh' : hi' ≤ 288) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ qq ∈ lim, qq.1 = r ∧ ((lo ≤ qq.2.1 ∧ qq.2.2 ≤ hi) ∨ (lo' ≤ qq.2.1 ∧ qq.2.2 ≤ hi'))) {q : BitVec 64}
    (h : InLim env lim q) :
    ∃ y < 640, ((8 + 24 * j + lo ≤ y ∧ y < 8 + 24 * j + hi) ∨ (8 + 24 * j + lo' ≤ y ∧ y < 8 + 24 * j + hi')) ∧
      q = a + BitVec.ofNat 64 y := by
  obtain ⟨qq, hq, b', sz, hb', h1, h2⟩ := h
  obtain ⟨hr, hq2⟩ := hl qq hq
  rw [hr, hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  unfold NoWrap at hnw
  have ts : s.toNat = a.toNat + (8 + 24 * j) := by rw [hs, off, toNat_add_ofNat _ _ (by omega)]
  rw [ts] at h1 h2
  refine ⟨q.toNat - a.toNat, by omega, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

section
variable {S : Nat} {m0 : MachineData}

theorem slot_true_eq (i j : Nat) : slot true i j = if i ≤ j then j + 1 else j := by simp [slot]

/-- **The half's parent link, (`kh`, `kv`) the key going up and (if `Bad` misses it) its length kept** by memory
that changes on the stack and in the half's bytes at the offsets `Bad` holds of, none the parent link's or slot
`j`'s. -/
theorem half_rest {d d' : DataMem} {H : Node} {j : Nat} {par : Option (BitVec 64 × Nat)} {kup : KV}
    {mk mv me kh kv : Bool} (hside : HSide (m0 := m0) (S := S) d H j kup)
    (hA : HalfAt d H j par kup mk mv me kh kv) {R : BitVec 64 → Prop} (hs : SameOutside d d' R) {Bad : Nat → Prop}
    (hR : ∀ q, R q → scratchRet m0 S q ∨ ∃ y < 640, Bad y ∧ q = H.addr + BitVec.ofNat 64 y)
    (hbL : ∀ y, Bad y → 8 ≤ y ∧ (y < 536 ∨ 538 ≤ y))
    (hbK : kh = true → ∀ y, Bad y → y < 8 + 24 * j ∨ 32 + 24 * j ≤ y)
    (hbV : kv = true → ∀ y, Bad y → y < 272 + 24 * j ∨ 296 + 24 * j ≤ y) :
    ((∀ y, Bad y → y < 538 ∨ 540 ≤ y) → WordAt d' (off H.addr 538) 2 H.keys.length) ∧ ParAt d' H.addr par ∧
      (kh = true → KeyAt d' H.addr j kup) ∧ (kv = true → ValAt d' H.addr j kup) := by
  obtain ⟨hL6, hjL, hel, hnw, hmap, -, -, hkup⟩ := hside
  obtain ⟨-, -, hlen, hpar, hkh, hkv⟩ := hA
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hraw : ∀ y < 640, ¬Bad y → ¬R (H.addr + BitVec.ofNat 64 y) := fun y hy hb hr => by
    rcases hR _ hr with h | ⟨y', hy', hb', he⟩
    · exact (hmap _ (Clone.inRange_add hy)).2 h
    · exact hb (off_inj (by omega) (by omega) he ▸ hb')
  have hoff : ∀ x t, x + t < 640 → ¬Bad (x + t) → ¬R (off H.addr x + BitVec.ofNat 64 t) := fun x t h hb => by
    rw [off, addr_add]; exact hraw _ h hb
  have hbuf : ∀ q, InRange kup.1.ptr (8 * kup.2.1.length) q → ¬R q := fun q hq hr => by
    rcases hR q hr with h | ⟨y, hy, -, rfl⟩
    · exact (hkup q hq).2 h
    · exact (hkup _ hq).1 (Clone.inRange_add hy)
  refine ⟨fun hbW => Clone.wordAt_congr hs hlen fun t ht => hoff _ _ (by omega) fun hb => by
      have := hbW _ hb; omega,
    parAt_congr hpar hs (fun t ht => hraw t (by omega) fun hb => by have := hbL _ hb; omega)
      fun t ht => hoff _ _ (by omega) fun hb => by have := hbL _ hb; omega, fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨w0, w8, w16, r1, r2, r3, r4⟩, hw⟩ := hkh h
    have hk : ∀ x t, 8 + 24 * j ≤ x + t → x + t < 32 + 24 * j → ¬R (off H.addr x + BitVec.ofNat 64 t) :=
      fun x t h1 h2 => hoff _ _ (by omega) fun hb => by have := hbK h _ hb; omega
    refine ⟨⟨Clone.usizeAt_congr hs w0 fun t ht => hk _ _ (by omega) (by omega), ?_, ?_, r1, r2, r3, r4⟩,
      fun i hi => Clone.usizeAt_congr hs (hw i hi) fun t ht => hbuf _ (by
        rw [off, addr_add]; exact Clone.inRange_add (by omega))⟩
    · rw [off_add] at w8 ⊢; exact Clone.usizeAt_congr hs w8 fun t ht => hk _ _ (by omega) (by omega)
    · rw [off_add] at w16 ⊢; exact Clone.usizeAt_congr hs w16 fun t ht => hk _ _ (by omega) (by omega)
  · exact Clone.esAt_congr hs (hkv h) fun t ht => hoff _ _ (by omega) fun hb => by have := hbV h _ hb; omega

/-- **The half's edges kept** by memory that changes on the stack and in the half's bytes at the offsets `Bad`
holds of, none an edge's. -/
theorem half_egap {d d' : DataMem} {H : Node} {j : Nat} {kup : KV} {me : Bool}
    (hside : HSide (m0 := m0) (S := S) d H j kup) (hegap : EGap d H.addr H.edges (j + 1) me)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) {Bad : Nat → Prop}
    (hR : ∀ q, R q → scratchRet m0 S q ∨ ∃ y < 640, Bad y ∧ q = H.addr + BitVec.ofNat 64 y)
    (hbE : ∀ y, Bad y → ∀ e < H.keys.length + 1,
      y < 544 + 8 * slot me (j + 1) e ∨ 552 + 8 * slot me (j + 1) e ≤ y) :
    EGap d' H.addr H.edges (j + 1) me := by
  obtain ⟨hL6, -, hel, hnw, hmap, -, -, -⟩ := hside
  have hnw' := hnw
  unfold NoWrap at hnw'
  intro e he
  have := slot_lt (mv := me) (i := j + 1) he
  refine Clone.usizeAt_congr hs (hegap e he) fun t ht hr => ?_
  rw [off, addr_add] at hr
  rcases hR _ hr with h' | ⟨y', hy', hb', heq⟩
  · exact (hmap _ (Clone.inRange_add (by omega))).2 h'
  · have := hbE _ (off_inj (by omega) (by omega) heq ▸ hb') e (by omega)
    omega

/-- **The half's keys and values kept** by memory that changes on the stack and in the half's bytes at the
offsets `Bad` holds of, none a key's or a value's. -/
theorem half_gap {d d' : DataMem} {H : Node} {j : Nat} {kup : KV} {mk mv : Bool}
    (hside : HSide (m0 := m0) (S := S) d H j kup) (hgap : Gap d H.addr H.keys j mk mv) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) {Bad : Nat → Prop}
    (hR : ∀ q, R q → scratchRet m0 S q ∨ ∃ y < 640, Bad y ∧ q = H.addr + BitVec.ofNat 64 y)
    (hbK : ∀ y, Bad y → ∀ e < H.keys.length, y < 8 + 24 * slot mk j e ∨ 32 + 24 * slot mk j e ≤ y)
    (hbV : ∀ y, Bad y → ∀ e < H.keys.length, y < 272 + 24 * slot mv j e ∨ 296 + 24 * slot mv j e ≤ y) :
    Gap d' H.addr H.keys j mk mv := by
  obtain ⟨hL6, -, -, hnw, hmap, hbufs, -, -⟩ := hside
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hoff : ∀ x t, x + t < 640 → ¬Bad (x + t) → ¬R (off H.addr x + BitVec.ofNat 64 t) := fun x t h hb hr => by
    rw [off, addr_add] at hr
    rcases hR _ hr with h' | ⟨y', hy', hb', he⟩
    · exact (hmap _ (Clone.inRange_add h)).2 h'
    · exact hb (off_inj (by omega) (by omega) he ▸ hb')
  refine gap_frame hgap hs fun e he => ⟨fun t ht => ?_, fun t ht => ?_, fun u hu hr => ?_⟩
  · have := slot_lt (mv := mk) (i := j) he
    exact hoff _ _ (by omega) fun hb => by have := hbK _ hb e he; omega
  · have := slot_lt (mv := mv) (i := j) he
    exact hoff _ _ (by omega) fun hb => by have := hbV _ hb e he; omega
  · have hb : InBufs H.keys (H.keys[e].1.ptr + BitVec.ofNat 64 u) := ⟨e, he, Clone.inRange_add hu⟩
    rcases hR _ hr with h' | ⟨y, hy, -, he'⟩
    · exact (hbufs _ hb).2 h'
    · exact (hbufs _ hb).1 (he' ▸ Clone.inRange_add hy)

/-- **The key going up's buffer kept** by memory that changes off it. -/
theorem keyBuf_keep {d d' : DataMem} {kup : KV} (h : KeyBuf d kup) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ q, InRange kup.1.ptr (8 * kup.2.1.length) q → ¬R q) : KeyBuf d' kup := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := h
  exact ⟨k1, k2, k3, k4, fun i hi => Clone.usizeAt_congr hs (k5 i hi) fun t ht => hR _ (by
    rw [off, addr_add]; exact Clone.inRange_add (by omega))⟩

end

/-- **The key going up's header written** at slot `j` of the node at `a` (region `r` at the slot): the ghosts 104
to 106, its buffer's words. -/
theorem key_wrote [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) {r n : Nat}
    {s a : BitVec 64} {j : Nat} (hb : env.regions[r]? = some (s, n)) (hn : 24 ≤ n) (hs : s = off a (8 + 24 * j))
    {kup : KV} (hK : UpKey kup env.vars) (hkb : KeyBuf m.dmem kup)
    (w0 : ∀ t < 8, findWrite r (0 + t) Sy.mem = some (.var 104, t))
    (w8 : ∀ t < 8, findWrite r (8 + t) Sy.mem = some (.var 105, t))
    (w16 : ∀ t < 8, findWrite r (16 + t) Sy.mem = some (.var 106, t)) : KeyAt m.dmem a j kup := by
  obtain ⟨k1, k2, k3, -⟩ := hK
  obtain ⟨b1, b2, b3, b4, b5⟩ := hkb
  have u0 := usize_wrote hm hb (o := 0) (by omega) w0
  have u8 := usize_wrote hm hb (o := 8) (by omega) w8
  have u16 := usize_wrote hm hb (o := 16) (by omega) w16
  rw [hs] at u0 u8 u16
  rw [off, BitVec.add_zero] at u0
  have c104 : ((Sym.var 104).eval env).toNat = kup.1.cap := by
    show (env.vars 104).toNat = _; rw [k1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have c105 : ((Sym.var 105).eval env).toNat = kup.1.ptr.toNat := by show (env.vars 105).toNat = _; rw [k2]
  have c106 : ((Sym.var 106).eval env).toNat = kup.2.1.length := by
    show (env.vars 106).toNat = _; rw [k3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [c104] at u0
  rw [c105] at u8
  rw [c106] at u16
  exact ⟨⟨u0, u8, u16, b1, b2, b3, b4⟩, b5⟩

/-- **The key going up's value written** at slot `j` of the node at `a` (region `r` at the slot): the ghosts 107
to 109. -/
theorem val_wrote [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) {r n : Nat}
    {s a : BitVec 64} {j : Nat} (hb : env.regions[r]? = some (s, n)) (hn : 288 ≤ n) (hs : s = off a (8 + 24 * j))
    (hnw : NoWrap a 640) (hj : j ≤ 6) {kup : KV} (hK : UpKey kup env.vars)
    (w264 : ∀ t < 8, findWrite r (264 + t) Sy.mem = some (.var 107, t))
    (w272 : ∀ t < 8, findWrite r (272 + t) Sy.mem = some (.var 108, t))
    (w280 : ∀ t < 8, findWrite r (280 + t) Sy.mem = some (.var 109, t)) : ValAt m.dmem a j kup := by
  obtain ⟨-, -, -, k4⟩ := hK
  unfold NoWrap at hnw
  have hnw24 : NoWrap (off a (272 + 24 * j)) 24 := by
    unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  have hval : ∀ (o v : Nat), o = 264 + 8 * v → off s o = off a (272 + 24 * j) + BitVec.ofNat 64 (8 * v) :=
    fun o v ho => by
      rw [hs, off_add, ho, show 8 + 24 * j + (264 + 8 * v) = 272 + 24 * j + 8 * v by omega, ← off_add]
  refine esAt_of_limbs hnw24 fun i => ?_
  match i with
  | ⟨0, _⟩ =>
    have := usize_wrote hm hb (o := 264) (by omega) w264
    rw [hval 264 0 rfl] at this
    rw [k4]; exact this
  | ⟨1, _⟩ =>
    have := usize_wrote hm hb (o := 272) (by omega) w272
    rw [hval 272 1 rfl] at this
    rw [k4]; exact this
  | ⟨2, _⟩ =>
    have := usize_wrote hm hb (o := 280) (by omega) w280
    rw [hval 280 2 rfl] at this
    rw [k4]; exact this

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **The half in its insertion's state**: its facts, its shape, its 640 bytes and the parent's, of the world. -/
theorem chalf_world (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    {mk mv me kh kv : Bool} {E : HFacts} {g' : Nat → BitVec 64} {d : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S mk mv me kh kv E) g' d) :
    ∃ H j σ bl, E H j g' ∧ H.keys.length ≤ 6 ∧ j ≤ H.keys.length ∧ H.edges.length = H.keys.length + 1 ∧
      WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ (H.addr, 640) ∈ bl ∧ NoWrap H.addr 640 ∧
      (g' 100, 640) ∈ bl ∧ NoWrap (g' 100) 640 ∧ (H.addr = g' 100 ∨ Apart H.addr 640 (g' 100) 640) := by
  obtain ⟨-, p, i, cx, l, kup, r, d1, hU, g100, -, -, -, hlen, -, -, hk1, hdf1, hs1, -, -, -, -, -, hE0⟩ := hP
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -, -⟩ := psp_world hpre hS hU hk1 hdf1 hs1
  obtain ⟨hie, hel, -⟩ := up_head hU
  have he12 : p.edges.length = 12 := by omega
  have hi11 : i ≤ 11 := by omega
  obtain ⟨hHa, -, hHe, hjL, -⟩ := half_shape hlen he12 hi11 (g' 130) l
  rw [← g100] at hpb hnwp hap
  refine ⟨_, _, σ, bl, hE0, half_len hlen he12 hi11 (g' 130) l, hjL, hHe, hWM, hk0, ?_, ?_, hpb, hnwp, ?_⟩ <;>
    rw [hHa, ← g100] <;> split
  exacts [hpb, hbb, hnwp, hnwb, .inl rfl, .inr (apart_symm hap)]

end

/-! ## On to the new edge -/

/-- `p + 8 j + c`: a slot of the edges. -/
theorem edge_off (p : BitVec 64) (j c : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 c) = off p (c + 8 * j) := by
  rw [add_eq, add_eq, mul_eq, off, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add,
    show j * 8 + c = c + 8 * j by omega]

/-- The half's ghosts with other ghosts that agree on them. -/
theorem hg_congr {H : Node} {j : Nat} {g' g'' : Nat → BitVec 64} (h : HG H j g')
    (hg : ∀ x ∈ [152, 132, 153, 157, 158, 150], g'' x = g' x) : HG H j g'' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hg
  obtain ⟨e152, e132, e153, e157, e158, e150⟩ := hg
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨e152.trans h1, by rw [e132]; exact h2, e153.trans h3, e157.trans h4, e158.trans h5, e150.trans h6⟩

/-- `ui4`'s facts from the half's ghosts, under `σUi4`. -/
theorem eu4_of [Kraken.Labels] {env : Env} {H : Node} {j : Nat} (h : HG H j env.vars) :
    EU4 H j (gOf σUi4 env) := by
  have hg : ∀ x, x ≠ 162 → x ≠ 163 → x ≠ 164 → gOf σUi4 env x = env.vars x := fun x h1 h2 h3 => by
    rw [gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  obtain ⟨h152, h132, -⟩ := id h
  refine ⟨hg_congr h fun x hx => by simp at hx; exact hg x (by omega) (by omega) (by omega), ?_, ?_, rfl⟩
  · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 152) (BinOp.apply .mul .W64 (env.vars 132)
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 552) = _
    rw [h152, bv_nat (env.vars 132), h132, edge_off]
  · show BinOp.apply .add .W64 (env.vars 152) (BitVec.ofNat 64 538) = _
    rw [add_eq, h152]

/-- **`ui4`'s aliases**: the new edge's slot from the half and the index, the length word, the parent. -/
theorem al_ui4 [Host] {k : Nat} {gB : Nat → BitVec 64} {D : MachineData} {a : BitVec 64} {j : Nat}
    (h152 : gB 152 = a) (h132 : gB 132 = BitVec.ofNat 64 j) (h162 : gB 162 = off a (552 + 8 * j))
    (h163 : gB 163 = off a 538) (h164 : gB 164 = gB 100) :
    ∀ q ∈ ui4.aliases, q.1.eval (ui4.envAt k gB D) = (ui4.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [ui4, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show BinOp.apply .add .W64 (gB 152) (BinOp.apply .mul .W64 (gB 132) (BitVec.ofNat 64 8)) =
      gB 162 + BitVec.ofInt 64 (-552)
    rw [add_eq, mul_eq, h152, h132, h162, off, show BitVec.ofInt 64 (-552) = -552 from rfl,
      show BitVec.ofNat 64 8 = 8 from rfl, BitVec.ofNat_add, BitVec.ofNat_mul,
      show BitVec.ofNat 64 552 = 552 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
    ring
  · show gB 152 = gB 163 + BitVec.ofInt 64 (-538)
    rw [h152, h163, off, show BitVec.ofInt 64 (-538) = -538 from rfl, show BitVec.ofNat 64 538 = 538 from rfl]
    ring
  · show gB 100 = gB 164 + BitVec.ofInt 64 0
    rw [h164, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **`ui4`'s regions, new**: the new edge's slot and the length word of the half, the parent's first word. -/
theorem ui4_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {σ : RtState}
    {bl : List (BitVec 64 × Nat)} {d : MachineData} (hWM : WorldM rt σ0 m0 tf σ bl d)
        (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {gB : Nat → BitVec 64} {a : BitVec 64} {j : Nat} (hj : j ≤ 6) (hHb : (a, 640) ∈ bl) (hnw : NoWrap a 640)
    (hpb : (gB 100, 640) ∈ bl) (hnwp : NoWrap (gB 100) 640) (hap : a = gB 100 ∨ Apart a 640 (gB 100) 640)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove")
    (h162 : gB 162 = off a (552 + 8 * j)) (h163 : gB 163 = off a 538) (h164 : gB 164 = gB 100) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) ui4 gB 6 := by
  have hp0 : gB 100 = off (gB 100) 0 := (BitVec.add_zero _).symm
  refine fresh_parts hpre hS hk0 hWM (by decide +kernel) (L := [(162, 8), (163, 2), (164, 8)]) rfl (by decide)
    h17 h5 hgot ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨by decide, _, hHb, 552 + 8 * j, by dsimp only; omega, h162⟩
    · exact ⟨by decide, _, hHb, 538, by dsimp only; omega, h163⟩
    · exact ⟨by decide, _, hpb, 0, by dsimp only; omega, by rw [h164]; exact hp0⟩
  have hfar : ∀ o n, o + n ≤ 640 → 0 < n → 8 ≤ o → Apart (off a o) n (gB 164) 8 := fun o n h1 h2 h3 => by
    rw [h164, hp0]
    rcases hap with rfl | hap
    · exact apart_same hnw h1 (by omega) h2 (by omega) (.inr h3)
    · exact apart_sub hnw hnwp hap h1 (by omega) h2 (by omega)
  refine .cons ?_ (.cons ?_ (.cons (fun _ h => by simp at h) .nil))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show Apart (gB 162) 8 (gB 163) 2
      rw [h162, h163]
      exact apart_same hnw (by omega) (by omega) (by decide) (by decide) (.inr (by omega))
    · show Apart (gB 162) 8 (gB 164) 8
      rw [h162]; exact hfar _ _ (by omega) (by decide) (by omega)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show Apart (gB 163) 2 (gB 164) 8
    rw [h163]; exact hfar _ _ (by omega) (by decide) (by omega)

omit [Host] in
/-- **A byte of a slot region** (region 6 at `s`, the slot `j` of the half) is the half's. -/
theorem slot_in {a s q : BitVec 64} {j o : Nat} (hnw : NoWrap a 640) (hj : j ≤ 6) (hs : s = off a (8 + 24 * j))
    (ho : o ≤ 288) (h1 : s.toNat ≤ q.toNat) (h2 : q.toNat < s.toNat + o) : InRange a 640 q := by
  have hnw' := hnw
  unfold NoWrap at hnw'
  have ts : s.toNat = a.toNat + (8 + 24 * j) := by rw [hs, off, toNat_add_ofNat _ _ (by omega)]
  exact (inRange_iff hnw).mpr ⟨by omega, by omega⟩

end

sym_walk wUi0 := run code jt cuts ui0.i ui0.S
sym_walk wUi1 := run code jt cuts ui1.i ui1.S
sym_walk wUi2 := run code jt cuts ui2.i ui2.S
sym_walk wUi3 := run code jt cuts ui3.i ui3.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The half's edges moved** (`ui2`): on to the new edge (`ui4`). -/
theorem ui2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui2
      (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true EU2)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui4
        (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true EU4)) g'' st' (rtRel σ0.own) ∧
        μ (.ui 4) g'' < μ (.ui 2) g') st := by
  have hc : Std0 ui2 = true := by decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨H, j, σ, bl, hE, hL6, hjL, -, hWM, hk0, hHb, hnwH, hpb, hnwp, hHp⟩ := chalf_world hpre hS hP
  obtain ⟨h152, h132, -⟩ := id hE
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUi2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σUi4 (ui2.envAt k g' st.data), ?_,
    mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set gq := gOf σUi4 (ui2.envAt k g' st.data) with hgq
  have hg : ∀ x, x ≠ 162 → x ≠ 163 → x ≠ 164 → gq x = g' x := fun x h1 h2 h3 => by
    rw [hgq, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  obtain ⟨-, h162, h163, h164⟩ := eu4_of (env := ui2.envAt k g' st.data) hE
  have e132 : gq 132 = BitVec.ofNat 64 j := by rw [hg 132 (by decide) (by decide) (by decide), bv_nat (g' 132), h132]
  have e152 : gq 152 = H.addr := (hg 152 (by decide) (by decide) (by decide)).trans h152
  refine next_as hA hm hpc (B := ui4) (σ := σUi4) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    (fresh2_kept (ui4_fresh hpre hS hWM hk0 (by omega) hHb hnwH hpb hnwp hHp
      ((hg 17 (by decide) (by decide) (by decide)).trans h17)
      ((hg 5 (by decide) (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide) (by decide)).trans h21⟩
      h162 h163 h164) (hm.kept_ro hA.wf))
    (al_ui4 e152 e132 h162 h163 h164)
    (fun q hq => alignB_bd hpre hS (c := ui4) (by decide +kernel)
      ((hg 17 (by decide) (by decide) (by decide)).trans h17) q hq) ?_
  refine chalf_step hpre hS hP (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf) (R := fun _ => False)
    (fun q _ => by rw [hmem]; rfl) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ h => by rw [hmem]; exact h)
    (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega) (by unfold BaseG SpG UpG at hx; omega)
      (by unfold BaseG SpG UpG at hx; omega)) fun H' j' hE' => eu4_of (env := ui2.envAt k g' st.data) hE'

/-- **The key at the half's end** (`ui3`): its header and value written at slot `j`, on to the new edge (`ui4`). -/
theorem ui3_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui3
      (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true false false EU3)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui4
        (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true EU4)) g'' st' (rtRel σ0.own) ∧
        μ (.ui 4) g'' < μ (.ui 3) g') st := by
  have hc : Std0 ui3 = true := by decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨H, j, σ, bl, hE, hL6, hjL, -, hWM, hk0, hHb, hnwH, hpb, hnwp, hHp⟩ := chalf_world hpre hS hP
  obtain ⟨⟨h152, h132, -⟩, h151, hjL'⟩ := id hE
  set env := ui3.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 151, 288) := rfl
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUi3 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σUi4 env, ?_,
    mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩, trivial⟩
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim env limK) := hm.sameOutside_within hA.wf (by decide +kernel)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hslot : ∀ q, InLim env limK q → ∃ y < 640, ((8 + 24 * j ≤ y ∧ y < 32 + 24 * j) ∨
      (272 + 24 * j ≤ y ∧ y < 296 + 24 * j)) ∧ q = H.addr + BitVec.ofNat 64 y := fun q h => by
    obtain ⟨y, hy, hb, he⟩ := slot_lim hnwH (by omega) h151 r6 (lo := 0) (hi := 24) (lo' := 264) (hi' := 288)
      (by decide) (by decide) (by decide) h
    exact ⟨y, hy, by omega, he⟩
  set gq := gOf σUi4 env with hgq
  have hg : ∀ x, x ≠ 162 → x ≠ 163 → x ≠ 164 → gq x = g' x := fun x h1 h2 h3 => by
    rw [hgq, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  obtain ⟨-, h162, h163, h164⟩ := eu4_of (env := env) hE.1
  have e132 : gq 132 = BitVec.ofNat 64 j := by rw [hg 132 (by decide) (by decide) (by decide), bv_nat (g' 132), h132]
  have e152 : gq 152 = H.addr := (hg 152 (by decide) (by decide) (by decide)).trans h152
  have hsplit : ∀ qq ∈ ui3.dirty ++ limK, (qq.1 = 6 ∧ qq.2.2 ≤ 288) ∨
      qq ∈ (ui3.dirty ++ limK).filter (fun qq : Nat × Nat × Nat => qq.1 != 6) := by decide +kernel
  refine At2.nextOut hA hm hpc (B := ui4) (σ := σUi4) (p := 6) (lim := limK) (by decide +kernel)
    (fresh2_kept (ui4_fresh hpre hS hWM hk0 (by omega) hHb hnwH hpb hnwp hHp
      ((hg 17 (by decide) (by decide) (by decide)).trans h17)
      ((hg 5 (by decide) (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide) (by decide)).trans h21⟩
      h162 h163 h164) hk1)
    (al_ui4 e152 e132 h162 h163 h164)
    (fun q hq => alignB_bd hpre hS (c := ui4) (by decide +kernel)
      ((hg 17 (by decide) (by decide) (by decide)).trans h17) q hq)
    ?_ ?_
  · rintro q (⟨qq, hq, b', sz, hb', h1, h2⟩ | h')
    · rcases hsplit qq hq with ⟨h6, hq2⟩ | hq'
      · rw [h6, r6, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ((worldM_out hWM ⟨_, hHb, slot_in hnwH (by omega) h151 hq2 (by omega) h2⟩ (g' := gq)).elim
          (fun h => .inr (.inl h)) .inl)
      · exact .inl (covered_all (σ := σUi4) (ex := []) (fun _ _ => rfl) (by decide +kernel)
          ⟨qq, hq', b', sz, hb', h1, h2⟩)
    · exact .inr (.inl h')
  refine chalf_step hpre hS hP hk1 ((df_leaf hm).trans hdf) hs (fun H' j' hE' q hq => ?_)
    (fun H' j' par kup hE' hK hside hHA => ?_)
    (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega) (by unfold BaseG SpG UpG at hx; omega)
      (by unfold BaseG SpG UpG at hx; omega)) fun H' j' hE' => eu4_of (env := env) hE'.1
  · obtain ⟨y, hy, -, rfl⟩ := hslot q hq
    exact .inr (by rw [← hE'.1.1, h152]; exact Clone.inRange_add hy)
  · obtain ⟨⟨e152', e132', -⟩, e151', ejL⟩ := hE'
    have ha : H'.addr = H.addr := e152'.symm.trans h152
    have hj : j' = j := by rw [← e132', h132]
    subst hj
    have hR : ∀ q, InLim env limK q → scratchRet m0 S q ∨ ∃ y < 640, ((8 + 24 * j' ≤ y ∧ y < 32 + 24 * j') ∨
        (272 + 24 * j' ≤ y ∧ y < 296 + 24 * j')) ∧ q = H'.addr + BitVec.ofNat 64 y := fun q hq =>
      .inr (by rw [ha]; exact hslot q hq)
    have hL' : H'.keys.length ≤ 6 := hside.1
    have hgap := hHA.1
    have he := half_egap hside hHA.2.1 hs hR fun y hy e he => .inl (by omega)
    obtain ⟨hlenF, hpar, -, -⟩ := half_rest hside hHA hs hR (fun y hy => by omega) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
    have hkb : KeyBuf st'.data.dmem kup := keyBuf_keep hside.2.2.2.2.2.2.1 hs fun q hq hr => by
      rcases hR q hr with h | ⟨y, hy, -, rfl⟩
      · exact (hside.2.2.2.2.2.2.2 _ hq).2 h
      · exact (hside.2.2.2.2.2.2.2 _ hq).1 (Clone.inRange_add hy)
    refine ⟨half_gap hside hgap hs hR (fun y hy e he => ?_) (fun y hy e he => ?_), he,
      hlenF fun y hy => by omega, hpar,
      fun _ => key_wrote hm r6 (by omega) e151' hK hkb (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      fun _ => val_wrote hm r6 (le_refl _) e151' (by rw [ha]; exact hnwH) (by omega) hK
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ <;>
    · rw [slot_true' (by omega)]; omega

/-- **The key's header written into the half** (`ui0`): then its values from the index on a slot on (`memmove`),
on to the value (`ui1`). -/
theorem ui0_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui0
      (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true false false false false EU0)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui1
        (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true false true false EU1)) g'' st' (rtRel σ0.own) ∧
        μ (.ui 1) g'' < μ (.ui 0) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ui0 = true := by decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨H, j, σ, bl, hE, hL6, hjL, -, hWM, hk0, hHb, hnwH, -, -, -⟩ := chalf_world hpre hS hP
  obtain ⟨⟨h152, h132, h153, -, h158, -⟩, h151, h154, h155, h156, hjl⟩ := id hE
  set a := H.addr with ha
  set L := H.keys.length with hLdef
  have hnw' := hnwH
  unfold NoWrap at hnw'
  set env := ui0.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 151, 288) := rfl
  have hwb : ∀ x < 640, (st.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx => by
    have := worldM_byte hpre hS hk0 hWM (.inr ⟨_, hHb, Clone.inRange_add hx⟩)
    exact ⟨this.1, this.2.2⟩
  have hdst : ∀ q, InRange (off a (296 + 24 * j)) (24 * (L - j)) q → InRange a 640 q := fun q h =>
    Clone.inRange_sub h (by omega) (by decide)
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUi0 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hk0.trans hk1
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  -- the leaf's writes: the frame's return word, the key's header
  have hs1 : SameOutside st.data.dmem st1.data.dmem (fun q => scratchRet m0 S q ∨ ∃ y < 640,
      (8 + 24 * j ≤ y ∧ y < 32 + 24 * j) ∧ q = a + BitVec.ofNat 64 y) :=
    (hm.sameOutside_within hA.wf (lim := limU0) (by decide +kernel)).mono fun q h => by
      rcases (inLim_append (l1 := [(0, 0, 8)]) (l2 := [(6, 16, 24), (6, 8, 16), (6, 0, 8)])).mp h with h | h
      · have hf := frame_of_lim hA (rs0_of_std hc) hS hC (lim := [(0, 0, 8)]) (by decide) h
        exact .inl (frame_stack hC hf.1 hf.2)
      · obtain ⟨y, hy, hb, he⟩ := slot_lim hnwH (by omega) h151 r6 (lo := 0) (hi := 24) (lo' := 0) (hi' := 24)
          (by decide) (by decide) (by decide) h
        exact .inr ⟨y, hy, by omega, he⟩
  -- the call's arguments
  have hrdi : reg st1.data .rdi = off a (296 + 24 * j) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.lit 272) (.bin .add .W64 (.var 152)
      (.var 154))) (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 272) (BinOp.apply .add .W64 (g' 152) (g' 154)) = _
    rw [add_eq, add_eq, h152, h154, off, show 296 + 24 * j = 272 + 24 * (j + 1) by omega, BitVec.ofNat_add]
    ac_rfl
  have hrsi : reg st1.data .rsi = off a (272 + 24 * j) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64
      (.var 153) (.lit 8))) (.lit 272)) (by decide +kernel)]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 152) (BinOp.apply .mul .W64 (g' 153) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 272) = _
    rw [h152, h153, edge_off, show 272 + 8 * (3 * j) = 272 + 24 * j by omega]
  have hrdx : (reg st1.data .rdx).toNat = 24 * (L - j) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 155) (by decide +kernel)]
    show (g' 155).toNat = _
    rw [h155, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwb1 : ∀ x < 640, (st1.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx => ⟨hk1 _ (hwb x hx).1, (hwb x hx).2⟩
  have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
    ⟨memmove_pre hpre hS hSr hk01 hrsp hnwH hwb1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
      (df_leaf hm).trans hdf⟩
  have hsplit : ∀ qq ∈ ui0.dirty ++ limU0 ++ [], (qq.1 = 6 ∧ qq.2.2 ≤ 288) ∨
      qq ∈ (ui0.dirty ++ limU0 ++ []).filter (fun qq : Nat × Nat × Nat => qq.1 != 6) := by decide +kernel
  refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := ui1) (σ := σUi1) (res := []) (resM := []) (p := 6)
    (lim := limU0) (clim := []) (cp := [])
    (Rc := fun q => scratch st1.data Sr q ∨ InRange (off a (296 + 24 * j)) (24 * (L - j)) q)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide)
      (by simp only [QB]; omega)⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ :=
    memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (by omega) hrdi hrsi hrdx hq
  set gq := gC σUi1 [] [] env st2.data with hgq
  have hgs : ∀ x, gq x = (sv σUi1 x).eval env := fun x => gC_gok σUi1 [] [] env st2.data x (by simp [exOf])
  have hg : ∀ x, x ≠ 151 → gq x = g' x := fun x hx => by rw [hgs, sv_of_not_mem _ (by simp; omega)]; rfl
  have e151 : gq 151 = g' 151 := by
    rw [hgs]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 152) (BinOp.apply .mul .W64 (g' 153) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 8) = _
    rw [h152, h153, edge_off, h151, show 8 + 8 * (3 * j) = 8 + 24 * j by omega]
  -- the memory's change: the stack, the key's header, the values moved
  have hs02 : SameOutside st.data.dmem st2.data.dmem (fun q => (scratchRet m0 S q ∨ ∃ y < 640,
      (8 + 24 * j ≤ y ∧ y < 32 + 24 * j) ∧ q = a + BitVec.ofNat 64 y) ∨
      (scratch st1.data Sr q ∨ InRange (off a (296 + 24 * j)) (24 * (L - j)) q)) := hs1.trans hs12
  have hR02 : ∀ q, ((scratchRet m0 S q ∨ ∃ y < 640, (8 + 24 * j ≤ y ∧ y < 32 + 24 * j) ∧ q = a + BitVec.ofNat 64 y) ∨
      (scratch st1.data Sr q ∨ InRange (off a (296 + 24 * j)) (24 * (L - j)) q)) →
      scratchRet m0 S q ∨ InRange a 640 q := fun q hq => by
    rcases hq with (h | ⟨y, hy, -, rfl⟩) | h | h
    · exact .inl h
    · exact .inr (Clone.inRange_add hy)
    · exact .inl (callee_out hC hSr hrsp h).2.2
    · exact .inr (hdst q h)
  have hWM2 := worldM_frame hpre hS hk0 hWM (hk1.trans hk12) hdf2 hs02 fun q hq =>
    (hR02 q hq).elim (.inr ∘ .inl) fun h => .inl ⟨_, hHb, h⟩
  refine ⟨⟨hs12.mono fun q hq => .inr (.inl hq),
      fun q hq => hq.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
        (worldM_out hWM ⟨_, hHb, hdst q h⟩ (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun r b' sz' hr t ht hrc => ?_, Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), ?_, ?_,
    (fun q hq => alignB_bd hpre hS (c := ui1) (by decide +kernel) ((hg 17 (by decide)).trans h17) q hq), ?_, ?_⟩
  · have hr7 : r < 7 := by
      have := regions_lt (B := ui0.toCut) (g' := g') hr
      have : ui0.rs.length = 7 := rfl
      omega
    rcases Nat.lt_or_ge r 6 with hr6 | hr6
    · rcases hrc with h | h
      · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr ht h
      · exact worldM_not_std hpre hS hA hc hk0 hWM hr6 hr ht ⟨_, hHb, hdst _ h⟩
    · obtain rfl : r = 6 := by omega
      rw [show (ui0.envAt k g' st.data).regions[6]? = some (g' 151, 288) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [h151, off, addr_add] at hrc
      rcases hrc with h | h
      · exact (hwb _ (by omega)).2 (callee_out hC hSr hrsp h).2.2
      · exact Clone.not_inRange_off (by omega) (by omega) (by omega) h
  · refine fresh_parts hpre hS (hk01.trans hk12) hWM2 (by decide +kernel) (L := [(151, 288)]) rfl (by decide)
      ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
      ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
        (hg 21 (by decide)).trans h21⟩ ?_ (.cons (fun _ h => by simp at h) .nil)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨by decide, _, hHb, 8 + 24 * j, by dsimp only; omega, e151.trans h151⟩
  · intro q hq
    simp only [ui1, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact al_slot ((hg 152 (by decide)).trans h152) ((hg 153 (by decide)).trans h153) (e151.trans h151)
  · rintro q (⟨qq, hq, b', sz', hb', h1, h2⟩ | h')
    · rcases hsplit qq hq with ⟨h6, hq2⟩ | hq'
      · rw [h6, r6, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ((worldM_out hWM ⟨_, hHb, slot_in hnwH (by omega) h151 hq2 (by omega) h2⟩ (g' := gq)).elim
          (fun h => .inr (.inl h)) .inl)
      · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
          ⟨qq, hq', b', sz', hb', h1, h2⟩)
    · exact .inr (.inl h')
  -- the half: the key's header at slot `j`, the values moved
  refine chalf_step hpre hS hP (hk1.trans hk12) hdf2 hs02 (fun H' j' hE' q hq => ?_)
    (fun H' j' par kup hE' hK hside hHA => ?_) (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega))
    fun H' j' hE' => ⟨hg_congr hE'.1 fun x hx => hg x (by simp at hx; omega), by rw [e151]; exact hE'.2.1,
      by rw [hg 156 (by decide)]; exact hE'.2.2.2.2.1, hE'.2.2.2.2.2⟩
  · rw [← hE'.1.1, h152]; exact hR02 q hq
  · obtain ⟨⟨e152', e132', -, -, e158', -⟩, e151', -⟩ := hE'
    have ha' : H'.addr = a := e152'.symm.trans h152
    have hj : j' = j := by rw [← e132', h132]
    subst hj
    have hL' : H'.keys.length = L := by
      have := hside.1
      have e := congrArg BitVec.toNat (e158'.symm.trans h158)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hside
    have hR1 : ∀ q, (scratchRet m0 S q ∨ ∃ y < 640, (8 + 24 * j' ≤ y ∧ y < 32 + 24 * j') ∧ q = a + BitVec.ofNat 64 y) →
        scratchRet m0 S q ∨ ∃ y < 640, (8 + 24 * j' ≤ y ∧ y < 32 + 24 * j') ∧ q = H'.addr + BitVec.ofNat 64 y :=
      fun q hq => by rw [ha']; exact hq
    have hgap1 := half_gap ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hHA.1 hs1 hR1
      (fun y hy e he => by rw [slot_true_eq]; split <;> omega) fun y hy e he => .inl (by rw [slot_false]; omega)
    have hegap1 := half_egap ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hHA.2.1 hs1 hR1 fun y hy e he => .inl (by omega)
    obtain ⟨hlenF1, hpar1, -, -⟩ := half_rest ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hHA hs1 hR1 (fun y hy => by omega)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    have hkb1 : KeyBuf st1.data.dmem kup := keyBuf_keep s7 hs1 fun q hq hr => by
      rcases hR1 q hr with h | ⟨y, hy, -, rfl⟩
      · exact (s8 _ hq).2 h
      · exact (s8 _ hq).1 (Clone.inRange_add hy)
    have hkey1 : KeyAt st1.data.dmem H'.addr j' kup := key_wrote hm r6 (by omega) e151' hK hkb1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hside1 : HSide (m0 := m0) (S := S) st1.data.dmem H' j' kup :=
      ⟨s1, s2, s3, s4, fun q hq => ⟨hk1 _ (s5 q hq).1, (s5 q hq).2⟩, s6, hkb1, s8⟩
    have hR2 : ∀ q, (scratch st1.data Sr q ∨ InRange (off a (296 + 24 * j')) (24 * (L - j')) q) →
        scratchRet m0 S q ∨ ∃ y < 640, (296 + 24 * j' ≤ y ∧ y < 296 + 24 * L) ∧ q = H'.addr + BitVec.ofNat 64 y := by
      rintro q (h | h)
      · exact .inl (callee_out hC hSr hrsp h).2.2
      · obtain ⟨y, hy, hb, he⟩ := inRange_at hnwH (by omega) (by omega) h
        exact .inr ⟨y, hy, by omega, by rw [ha']; exact he⟩
    have hby' := hby
    rw [← ha', ← hL'] at hby'
    have hgap2 := gap_vals (by omega) (by omega) (by unfold NoWrap at s4 ⊢; omega) hgap1 hby' hs12 (fun q hq => by
        rcases hq with h | h
        · exact .inr fun h' => h'.elim (fun h' => (s5 q (by unfold InRange at h' ⊢; omega)).2
            (callee_out hC hSr hrsp h).2.2) fun h' => (s6 q h').2 (callee_out hC hSr hrsp h).2.2
        · exact .inl (by rw [← ha', ← hL'] at h; exact h))
      fun q h h' => (s6 q h).1 (by unfold InRange at h' ⊢; omega)
    have hegap2 := half_egap hside1 hegap1 hs12 hR2 fun y hy e he => .inl (by omega)
    obtain ⟨hlenF2, hpar2, hkey2, -⟩ := half_rest (kh := true) (kv := false) hside1
      ⟨hgap1, hegap1, hlenF1 fun y hy => by omega, hpar1, fun _ => hkey1, fun h => absurd h (by decide)⟩ hs12 hR2
      (fun y hy => by omega)
      (fun _ y hy => .inr (by omega)) (fun h => absurd h (by decide))
    exact ⟨hgap2, hegap2, hlenF2 fun y hy => by omega, hpar2, hkey2, fun h => absurd h (by decide)⟩

/-- **The key's value written into the half** (`ui1`): then its edges from the index on an edge on (`memmove`),
on to the new edge (`ui2`). -/
theorem ui1_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui1
      (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true false true false EU1)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui2
        (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true EU2)) g'' st' (rtRel σ0.own) ∧
        μ (.ui 2) g'' < μ (.ui 1) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ui1 = true := by decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨H, j, σ, bl, hE, hL6, hjL, hel, hWM, hk0, hHb, hnwH, -, -, -⟩ := chalf_world hpre hS hP
  obtain ⟨⟨h152, h132, h153, -, h158, h150⟩, h151, h156, hjl⟩ := id hE
  set a := H.addr with ha
  set L := H.keys.length with hLdef
  have hnw' := hnwH
  unfold NoWrap at hnw'
  set env := ui1.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 151, 288) := rfl
  have hwb : ∀ x < 640, (st.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx => by
    have := worldM_byte hpre hS hk0 hWM (.inr ⟨_, hHb, Clone.inRange_add hx⟩)
    exact ⟨this.1, this.2.2⟩
  have hdst : ∀ q, InRange (off a (552 + 8 * (j + 1))) (8 * (L - j)) q → InRange a 640 q := fun q h =>
    Clone.inRange_sub h (by omega) (by decide)
  have e132 : g' 132 = BitVec.ofNat 64 j := by rw [bv_nat (g' 132), h132]
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUi1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hk0.trans hk1
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  -- the leaf's writes: the frame's return word, the key's value
  have hs1 : SameOutside st.data.dmem st1.data.dmem (fun q => scratchRet m0 S q ∨ ∃ y < 640,
      (272 + 24 * j ≤ y ∧ y < 296 + 24 * j) ∧ q = a + BitVec.ofNat 64 y) :=
    (hm.sameOutside_within hA.wf (lim := limU1) (by decide +kernel)).mono fun q h => by
      rcases (inLim_append (l1 := [(0, 0, 8)]) (l2 := [(6, 280, 288), (6, 272, 280), (6, 264, 272)])).mp h with h | h
      · have hf := frame_of_lim hA (rs0_of_std hc) hS hC (lim := [(0, 0, 8)]) (by decide) h
        exact .inl (frame_stack hC hf.1 hf.2)
      · obtain ⟨y, hy, hb, he⟩ := slot_lim hnwH (by omega) h151 r6 (lo := 264) (hi := 288) (lo' := 264)
          (hi' := 288) (by decide) (by decide) (by decide) h
        exact .inr ⟨y, hy, by omega, he⟩
  -- the call's arguments
  have hrdi : reg st1.data .rdi = off a (552 + 8 * (j + 1)) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.lit 560) (.bin .add .W64 (.var 152)
      (.bin .mul .W64 (.var 132) (.lit 8)))) (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 560) (BinOp.apply .add .W64 (g' 152) (BinOp.apply .mul .W64 (g' 132)
      (BitVec.ofNat 64 8))) = _
    rw [add_eq, add_eq, mul_eq, h152, e132, off, show 552 + 8 * (j + 1) = 560 + 8 * j by omega, BitVec.ofNat_add,
      BitVec.ofNat_mul]
    ac_rfl
  have hrsi : reg st1.data .rsi = off a (544 + 8 * (j + 1)) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64
      (.var 150) (.lit 8))) (.lit 544)) (by decide +kernel)]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 152) (BinOp.apply .mul .W64 (g' 150) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 544) = _
    rw [h152, h150, edge_off]
  have hrdx : (reg st1.data .rdx).toNat = 8 * (L - j) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 156) (by decide +kernel)]
    show (g' 156).toNat = _
    rw [h156, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwb1 : ∀ x < 640, (st1.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx => ⟨hk1 _ (hwb x hx).1, (hwb x hx).2⟩
  have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
    ⟨memmove_pre hpre hS hSr hk01 hrsp hnwH hwb1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
      (df_leaf hm).trans hdf⟩
  have hsplit : ∀ qq ∈ ui1.dirty ++ limU1 ++ [], (qq.1 = 6 ∧ qq.2.2 ≤ 288) ∨
      qq ∈ (ui1.dirty ++ limU1 ++ []).filter (fun qq : Nat × Nat × Nat => qq.1 != 6) := by decide +kernel
  refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := ui2) (σ := []) (res := []) (resM := []) (p := 6)
    (lim := limU1) (clim := []) (cp := [])
    (Rc := fun q => scratch st1.data Sr q ∨ InRange (off a (552 + 8 * (j + 1))) (8 * (L - j)) q)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide)
      (by simp only [QB]; omega)⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ :=
    memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (by omega) hrdi hrsi hrdx hq
  set gq := gC [] [] [] env st2.data with hgq
  have hg : ∀ x, gq x = g' x := fun x => by rw [hgq, gC_gok [] [] [] env st2.data x (by simp [exOf])]; rfl
  have hs02 : SameOutside st.data.dmem st2.data.dmem (fun q => (scratchRet m0 S q ∨ ∃ y < 640,
      (272 + 24 * j ≤ y ∧ y < 296 + 24 * j) ∧ q = a + BitVec.ofNat 64 y) ∨
      (scratch st1.data Sr q ∨ InRange (off a (552 + 8 * (j + 1))) (8 * (L - j)) q)) := hs1.trans hs12
  have hR02 : ∀ q, ((scratchRet m0 S q ∨ ∃ y < 640, (272 + 24 * j ≤ y ∧ y < 296 + 24 * j) ∧
      q = a + BitVec.ofNat 64 y) ∨ (scratch st1.data Sr q ∨ InRange (off a (552 + 8 * (j + 1))) (8 * (L - j)) q)) →
      scratchRet m0 S q ∨ InRange a 640 q := fun q hq => by
    rcases hq with (h | ⟨y, hy, -, rfl⟩) | h | h
    · exact .inl h
    · exact .inr (Clone.inRange_add hy)
    · exact .inl (callee_out hC hSr hrsp h).2.2
    · exact .inr (hdst q h)
  refine ⟨⟨hs12.mono fun q hq => .inr (.inl hq),
      fun q hq => hq.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
        (worldM_out hWM ⟨_, hHb, hdst q h⟩ (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun r b' sz' hr t ht hrc => ?_, Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq), (fun q hq => by cases hq),
    ?_, ?_⟩
  · have hr7 : r < 7 := by
      have := regions_lt (B := ui1.toCut) (g' := g') hr
      have : ui1.rs.length = 7 := rfl
      omega
    rcases Nat.lt_or_ge r 6 with hr6 | hr6
    · rcases hrc with h | h
      · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr ht h
      · exact worldM_not_std hpre hS hA hc hk0 hWM hr6 hr ht ⟨_, hHb, hdst _ h⟩
    · obtain rfl : r = 6 := by omega
      rw [show (ui1.envAt k g' st.data).regions[6]? = some (g' 151, 288) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [h151, off, addr_add] at hrc
      rcases hrc with h | h
      · exact (hwb _ (by omega)).2 (callee_out hC hSr hrsp h).2.2
      · exact Clone.not_inRange_off (by omega) (by omega) (by omega) h
  · rintro q (⟨qq, hq, b', sz', hb', h1, h2⟩ | h')
    · rcases hsplit qq hq with ⟨h6, hq2⟩ | hq'
      · rw [h6, r6, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ((worldM_out hWM ⟨_, hHb, slot_in hnwH (by omega) h151 hq2 (by omega) h2⟩ (g' := gq)).elim
          (fun h => .inr (.inl h)) .inl)
      · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
          ⟨qq, hq', b', sz', hb', h1, h2⟩)
    · exact .inr (.inl h')
  -- the half: the key's value at slot `j`, the edges moved
  refine chalf_step hpre hS hP (hk1.trans hk12) hdf2 hs02 (fun H' j' hE' q hq => ?_)
    (fun H' j' par kup hE' hK hside hHA => ?_) (fun x _ => hg x)
    fun H' j' hE' => hg_congr hE'.1 fun x _ => hg x
  · rw [← hE'.1.1, h152]; exact hR02 q hq
  · obtain ⟨⟨e152', e132', -, -, e158', -⟩, e151', -⟩ := hE'
    have ha' : H'.addr = a := e152'.symm.trans h152
    have hj : j' = j := by rw [← e132', h132]
    subst hj
    have hL' : H'.keys.length = L := by
      have := hside.1
      have e := congrArg BitVec.toNat (e158'.symm.trans h158)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hside
    have hR1 : ∀ q, (scratchRet m0 S q ∨ ∃ y < 640, (272 + 24 * j' ≤ y ∧ y < 296 + 24 * j') ∧
        q = a + BitVec.ofNat 64 y) → scratchRet m0 S q ∨ ∃ y < 640, (272 + 24 * j' ≤ y ∧ y < 296 + 24 * j') ∧
        q = H'.addr + BitVec.ofNat 64 y := fun q hq => by rw [ha']; exact hq
    have hgap1 := half_gap ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hHA.1 hs1 hR1
      (fun y hy e he => .inr (by rw [slot_true_eq]; split <;> omega)) fun y hy e he => by
        rw [slot_true_eq]; split <;> omega
    have hegap1 := half_egap ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hHA.2.1 hs1 hR1 fun y hy e he => .inl (by omega)
    obtain ⟨hlenF1, hpar1, hkey1, -⟩ := half_rest ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hHA hs1 hR1 (fun y hy => by omega)
      (fun _ y hy => .inr (by omega)) (fun h => absurd h (by decide))
    have hval1 : ValAt st1.data.dmem H'.addr j' kup := val_wrote hm r6 (le_refl _) e151' s4 (by omega) hK
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hkb1 : KeyBuf st1.data.dmem kup := keyBuf_keep s7 hs1 fun q hq hr => by
      rcases hR1 q hr with h | ⟨y, hy, -, rfl⟩
      · exact (s8 _ hq).2 h
      · exact (s8 _ hq).1 (Clone.inRange_add hy)
    have hside1 : HSide (m0 := m0) (S := S) st1.data.dmem H' j' kup :=
      ⟨s1, s2, s3, s4, fun q hq => ⟨hk1 _ (s5 q hq).1, (s5 q hq).2⟩, s6, hkb1, s8⟩
    have hR2 : ∀ q, (scratch st1.data Sr q ∨ InRange (off a (552 + 8 * (j' + 1))) (8 * (L - j')) q) →
        scratchRet m0 S q ∨ ∃ y < 640, (552 + 8 * (j' + 1) ≤ y ∧ y < 552 + 8 * (L + 1)) ∧
          q = H'.addr + BitVec.ofNat 64 y := by
      rintro q (h | h)
      · exact .inl (callee_out hC hSr hrsp h).2.2
      · obtain ⟨y, hy, hb, he⟩ := inRange_at hnwH (by omega) (by omega) h
        exact .inr ⟨y, hy, by omega, by rw [ha']; exact he⟩
    have e8 : 8 * (L - j') = 8 * (H'.edges.length - (j' + 1)) := by omega
    have hby' := hby
    rw [← ha', e8] at hby'
    have hegap2 := egap_move (by omega) (by omega) hegap1 hby' hs12 fun q hq => by
      rcases hq with h | h
      · exact .inr fun h' => (s5 q h').2 (callee_out hC hSr hrsp h).2.2
      · exact .inl (by rw [← ha', e8] at h; exact h)
    have hgap2 := half_gap hside1 hgap1 hs12 hR2 (fun y hy e he => .inr (by rw [slot_true_eq]; split <;> omega))
      fun y hy e he => .inr (by rw [slot_true_eq]; split <;> omega)
    obtain ⟨hlenF2, hpar2, hkey2, hval2⟩ := half_rest (kh := true) (kv := true) hside1
      ⟨hgap1, hegap1, hlenF1 fun y hy => by omega, hpar1, hkey1, fun _ => hval1⟩ hs12 hR2 (fun y hy => by omega)
      (fun _ y hy => .inr (by omega)) (fun _ y hy => .inr (by omega))
    exact ⟨hgap2, hegap2, hlenF2 fun y hy => by omega, hpar2, hkey2, hval2⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
