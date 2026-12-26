module

public import ProverX64V3Clmul.Ntt.Transpose.Head
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a tile's start

`head_c98`: from the head's leaf at `.L…_13` (`head_step`'s `k98`), the machine is at the cut `c98`
with the captured values as regions and ghosts (`VG`): the tile's length is the chunk (the tile is
one of the output's chunks), its address in the output `outAddr t 0`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverAsm.Witness.X64.Tramp (Mapped.append)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The captured values' ghosts from `.L…_13` on: the addresses of `tile_rows`, `row_words`, `pad`,
`rows` and `stream`, the message's address and length, the tile's length (the chunk) and its address
in the output. -/
def VG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 24 = x.c.pTileRows ∧ g 25 = x.c.pRowWords ∧ g 26 = x.c.pPad ∧ g 27 = x.c.pRows ∧
    g 28 = x.c.pStream ∧ g 34 = x.c.msg ∧ g 35 = BitVec.ofNat 64 x.c.msgLen ∧
    g 43 = BitVec.ofNat 64 x.c.chunk ∧ g 44 = x.c.outAddr (g 30).toNat 0

/-- **At a tile's start** (`.L…_13`, and after `register`): the head's facts (`Ph`) and the values. -/
def PT [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ph x g d ∧ VG x g

end

public section
variable [Kraken.Labels] {x : Ctx}

theorem tr_mem : (x.c.pTileRows, 8) ∈ roRegions x := by simp [roRegions, tlmRegions, TCapture.reads]
theorem rw_mem : (x.c.pRowWords, 8) ∈ roRegions x := by simp [roRegions, tlmRegions, TCapture.reads]
theorem pad_mem : (x.c.pPad, 8) ∈ roRegions x := by simp [roRegions, tlmRegions, TCapture.reads]
theorem rows_mem : (x.c.pRows, 8) ∈ roRegions x := by simp [roRegions, tlmRegions, TCapture.reads]
theorem st_mem : (x.c.pStream, 1) ∈ roRegions x := by simp [roRegions, tlmRegions, TCapture.reads]

/-- The tile is a whole chunk of the output. -/
theorem Ok.tile_le (hx : Ok x) {t : Nat} (ht : t < (reg x.m0 .rdx).toNat)
    (hlo : (reg x.m0 .rsi).toNat ≤ t) : x.c.chunk * t + x.c.chunk ≤ x.c.outLen := by
  have h := hx.tiles (Nat.lt_of_le_of_lt hlo ht)
  rw [hx.outLen_eq, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem out_mem : (x.c.out, 8 * x.c.outLen) ∈ tlmRegions x.c x.a := by simp [tlmRegions]

omit [Kraken.Labels] in
theorem tileBytes_length {d : DataMem} {t i : Nat} : (x.c.tileBytes d t i).length = 8 := by
  unfold TCapture.tileBytes
  split <;> simp [NativeRustcX64.bytesOf]

/-- Byte `j` of word `i` of an earlier tile `t'` is a byte of the output. -/
theorem Ok.outByte (hx : Ok x) {t' t i j : Nat} (hlo : (reg x.m0 .rsi).toNat ≤ t') (ht : t' < t)
    (hhi : t ≤ (reg x.m0 .rdx).toNat) (hi : i < x.c.chunk) (hj : j < 8) :
    InRange x.c.out (8 * x.c.outLen) (x.c.outAddr t' i + BitVec.ofNat 64 j) := by
  have hti := hx.tiles (by omega)
  have hnw := hx.noWrapR _ out_mem
  unfold NoWrap at hnw
  have hle : (t' + 1) * x.c.chunk ≤ x.c.tiles * x.c.chunk := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hle
  have ho := hx.outLen_eq
  rw [Nat.mul_comm x.c.chunk] at ho
  refine inRange_off (by omega) ?_
  generalize t' * x.c.chunk = p at *
  generalize x.c.tiles * x.c.chunk = q at *
  omega

/-- The tiles before `t` stay done under writes in a step's bytes (`Foot`). -/
theorem Done.trans (hx : Ok x) {t : Nat} (ht : t ≤ (reg x.m0 .rdx).toNat) {d d' : DataMem}
    (h : Done x t d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ a, W a → Foot x a) : Done x t d' := fun t' h1 h2 i hi j hj ↦ by
  have hin := hx.outByte h1 h2 ht hi (by rw [tileBytes_length] at hj; exact hj)
  rw [hs _ fun hw ↦ hx.notFoot out_mem hin (mapped_of_inRange hx.2.2.2.2.2.2.2.2.1 hin) (hW _ hw)]
  exact h t' h1 h2 i hi j hj

/-- The runtime at the head stays under writes on the call's stack. -/
theorem RtNow.trans (hx : Ok x) {d d' : MachineData} (h : RtNow x d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → scratchRet x.m0 x.n a) : RtNow x d' := by
  obtain ⟨σ, l, ⟨hrt, hts, h3, h4, h5, h6, hth⟩, ho, hh⟩ := h
  refine ⟨σ, l, ⟨⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun hw ↦ ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi hw ↦ hx.gotOffStack hl hi (hW _ hw)⟩,
    fun i hi ↦ ⟨(hts i hi).1.of_sameOutside hk hs fun j hj _ hw ↦
      hx.scratchOff i hi _ (.inl (inRange_self hj)) (hW _ hw), (hts i hi).2.1, (hts i hi).2.2.1,
      (hts i hi).2.2.2.1, (hts i hi).2.2.2.2.1,
      fun p hp ↦ ⟨hk p ((hts i hi).2.2.2.2.2.1 p hp).1, ((hts i hi).2.2.2.2.2.1 p hp).2⟩,
      (hts i hi).2.2.2.2.2.2⟩, h3, h4, h5, h6, hth⟩, ho, hh.frame hs fun p hp ↦ .inl (hx.stackMapped (hW p hp))⟩
  have hst := hW p hw
  rcases h5 p hp with h | h | ⟨i, hi, h⟩
  · exact hx.stackNotOwn hst h
  · have := hx.stackMapped hst
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hx.scratchOff i hi p (.inr h) hst

end

public section
variable [Host] {k : Nat} {x : Ctx}

/-- The tile's length, as the head computes it: the chunk. -/
theorem v43_eval {env : Env} {a c : Nat} {u : BitVec 64} (ha : a < 2 ^ 64)
    (hle : c * u.toNat + c ≤ a) (h6 : env.load 6 8 8 = BitVec.ofNat 64 c)
    (h16 : env.load 6 16 8 = BitVec.ofNat 64 a) (h30 : env.vars 30 = u) :
    v43S.eval env = BitVec.ofNat 64 c := by
  have hc : c < 2 ^ 64 := by omega
  have hs : (BitVec.ofNat 64 a - BitVec.ofNat 64 c * u).toNat = a - c * u.toNat := by
    have hm : (BitVec.ofNat 64 c * u).toNat = c * u.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    generalize c * u.toNat = p at *
    omega
  simp only [v43S, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, h6, h16, h30]
  rw [ite_eq_left_iff.mpr]
  intro hlt
  exfalso
  apply hlt
  simp only [BitVec.ult, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Bool.not_eq_true', decide_eq_false_iff_not]
  generalize c * u.toNat = p at *
  omega

/-- The tile's address in the output, as the head computes it. -/
theorem v44_eval {env : Env} {c : Nat} {out u : BitVec 64} (hc : c < 2 ^ 64)
    (h0 : env.load 6 0 8 = out) (h6 : env.load 6 8 8 = BitVec.ofNat 64 c) (h30 : env.vars 30 = u) :
    v44S.eval env = out + BitVec.ofNat 64 (8 * (u.toNat * c + 0)) := by
  simp only [v44S, Sym.eval, BinOp.apply, low_W64, ext_W64, h0, h6, h30]
  congr 1
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq, Nat.add_zero, Nat.mul_comm u.toNat c]
  generalize c * u.toNat = p
  show p % 2 ^ 64 * 2 ^ 3 % 2 ^ 64 = 8 * p % 2 ^ 64
  rw [Nat.mod_mul_mod, Nat.mul_comm, show (2 : Nat) ^ 3 = 8 from rfl]

/-- The regions `.L…_13` adds, the five values: data memory, apart from the frame and the cell, off
the outer memory. -/
theorem fresh98 (hx : Ok x) {g' : Nat → BitVec 64} {d : MachineData} (hHG : HG x g') (hVG : VG x g')
    (e17 : g' 17 = x.fb) (hk' : KeptRel (rtRel x.Rel) x.m0.dmem d.dmem) : Fresh2 x.m0 d x.Out c98 g' 9 := by
  obtain ⟨h20, h21, h22, h23, h29, h41, -⟩ := hHG
  obtain ⟨e24, e25, e26, e27, e28, e34, e35, e43, e44⟩ := hVG
  have hmap := hx.capture
  have hb : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (c98.regions g')[r]? = some (b, n) →
      ∃ q, c98.rs[r]? = some q ∧ b = g' q.1 ∧ n = q.2 := regions_some
  have hrw : ∀ r, ∀ r2 b2 n2, r2 ≠ r → (c98.regions g')[r2]? = some (b2, n2) → r2 ∉ c98.ro →
      0 < n2 ∧ ∀ j < n2, scratchRet x.m0 x.n (b2 + BitVec.ofNat 64 j) ∨
        InScratch x.cell (x.lines 0) (b2 + BitVec.ofNat 64 j) := fun r r2 b2 n2 _ hb2 hro2 ↦ by
    obtain ⟨q2, hq2, rfl, rfl⟩ := hb hb2
    rcases r2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | r2
    · simp [c98, base, rsV, rsH, rs0] at hq2
      subst hq2
      dsimp only
      rw [e17]
      exact hx.frameRet
    iterate 7 exact absurd (by decide) hro2
    · simp [c98, base, rsV, rsH, rs0] at hq2
      subst hq2
      dsimp only
      rw [show g' 29 = x.cell from h29]
      exact ⟨by decide, fun j hj ↦ .inr (.inl (inRange_self hj))⟩
    · rcases r2 with _ | _ | _ | _ | _ | r2
      iterate 5 exact absurd (by decide) hro2
      · simp [c98, base, rsV, rsH, rs0] at hq2
  intro r hr b n hbr
  obtain ⟨q, hq, rfl, rfl⟩ := hb hbr
  have one : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ roRegions x → 0 < n → Mapped x.m0.dmem a n →
      r ∈ c98.ro → r ∉ c98.born → c98.rs[r]? = some (q.1, n) → g' q.1 = a →
      Mapped d.dmem (g' q.1) n ∧ NoWrap (g' q.1) n ∧
      (∀ r2 b2 n2, r2 ≠ r → (c98.regions g')[r2]? = some (b2, n2) → (r ∉ c98.ro ∨ r2 ∉ c98.ro) →
        Apart (g' q.1) n b2 n2) ∧
      (r ∉ c98.born → ∀ i < n, ¬x.Out (g' q.1 + BitVec.ofNat 64 i)) ∧
      (r ∈ c98.born → ∀ i < n, x.Out (g' q.1 + BitVec.ofNat 64 i) ∨
        x.m0.dmem.get? (g' q.1 + BitVec.ofNat 64 i) = none) := by
    intro a n hq' hn hma hro hbo _ ha
    rw [ha]
    exact hx.freshRo hq' hn hro hbo (hx.roKept hq' hma hk') (hrw r)
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  iterate 9 exact absurd hr (by decide)
  rcases r with _ | _ | _ | _ | _ | r
  · simp only [c98, base, rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    exact one tr_mem (by decide) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) rfl e24
  · simp only [c98, base, rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    exact one rw_mem (by decide) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) rfl e25
  · simp only [c98, base, rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    exact one pad_mem (by decide) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) rfl e26
  · simp only [c98, base, rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    exact one rows_mem (by decide) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) rfl e27
  · simp only [c98, base, rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    refine one st_mem (by decide) (fun i hi ↦ ?_) (by decide) (by decide) rfl e28
    obtain rfl : i = 0 := by omega
    rw [show x.c.pStream + BitVec.ofNat 64 0 = x.c.pStream from BitVec.add_zero _,
      hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  · simp [c98, base, rsV, rsH, rs0] at hq

/-- **The aliases of the values' regions** (`aliasesV`) at a cut whose first fourteen regions are
`.L…_13`'s. -/
theorem aliasesV_eval (hx : Ok x) {c : Cut2} (hc : c.rs.take 14 = rsV) {g' : Nat → BitVec 64}
    {d : MachineData} (hHG : HG x g') (hVG : VG x g') (hmo' : MemOk x d.dmem) : ∀ q ∈ aliasesV,
      q.1.eval (c.envAt k g' d) = (c.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨e24, e25, e26, e27, e28, -, -, -, -⟩ := hVG
  have hmap := hx.capture
  have bs : ∀ {r : Nat} {a : BitVec 64} {n : Nat}, (c.envAt k g' d).regions[r]? = some (a, n) →
      a = (c.envAt k g' d).base r + BitVec.ofInt 64 0 := base_at
  have hr : ∀ r, r < 14 → (c.envAt k g' d).regions[r]? = (rsV[r]?).map fun p ↦ (g' p.1, p.2) :=
    fun r hr ↦ by
      show (c.regions g')[r]? = _
      rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc]
  have hb7' : (c.envAt k g' d).regions[7]? = some (x.c.cap, 56) := by
    rw [hr 7 (by decide), ← hHG.2.2.2.1]; rfl
  have hb9 : (c.envAt k g' d).regions[9]? = some (x.c.pTileRows, 8) := by
    rw [hr 9 (by decide), ← e24]; rfl
  have hb10 : (c.envAt k g' d).regions[10]? = some (x.c.pRowWords, 8) := by
    rw [hr 10 (by decide), ← e25]; rfl
  have hb11 : (c.envAt k g' d).regions[11]? = some (x.c.pPad, 8) := by
    rw [hr 11 (by decide), ← e26]; rfl
  have hb12 : (c.envAt k g' d).regions[12]? = some (x.c.pRows, 8) := by
    rw [hr 12 (by decide), ← e27]; rfl
  have hb13 : (c.envAt k g' d).regions[13]? = some (x.c.pStream, 1) := by
    rw [hr 13 (by decide), ← e28]; rfl
  have cw' : ∀ (o : Nat) (a w : BitVec 64), o + 8 ≤ 56 → x.c.cap + BitVec.ofNat 64 o = a →
      KeccakF.WordAt x.m0.dmem a w → (Sym.load 7 o 8).eval (c.envAt k g' d) = w :=
    fun o a w ho ha hw ↦ load_at hb7' ha (hmo'.word hx cap_mem (o := o) ho ha hw)
  have hc9 : c.rs.take 9 = rsH := by
    rw [show (9 : Nat) = min 9 14 from rfl, ← List.take_take, hc]; rfl
  intro q hq
  simp only [aliasesV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact aliasesH_eval (c := c) hx hc9 hHG hmo' q hq
  · show g' 24 = _; rw [e24]; exact bs hb9
  · show g' 25 = _; rw [e25]; exact bs hb10
  · show g' 26 = _; rw [e26]; exact bs hb11
  · show g' 27 = _; rw [e27]; exact bs hb12
  · show g' 28 = _; rw [e28]; exact bs hb13
  · rw [cw' 0 _ _ (by decide) (BitVec.add_zero _) hmap.2.2.2.2.2.2.2.1]; exact bs hb9
  · rw [cw' 8 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.1]; exact bs hb10
  · rw [cw' 16 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.1]; exact bs hb11
  · rw [cw' 40 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact bs hb12
  · rw [cw' 48 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact bs hb13

/-- **The values the head reads**, as ghosts `g'` that hold them: the captured values (`VG`). -/
theorem head_VG (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d)
    {g' : Nat → BitVec 64} (h24 : g' 24 = (Sym.load 7 0 8).eval (head.envAt k g d))
    (h25 : g' 25 = (Sym.load 7 8 8).eval (head.envAt k g d))
    (h26 : g' 26 = (Sym.load 7 16 8).eval (head.envAt k g d))
    (h34 : g' 34 = (Sym.load 7 24 8).eval (head.envAt k g d))
    (h35 : g' 35 = (Sym.load 7 32 8).eval (head.envAt k g d))
    (h27 : g' 27 = (Sym.load 7 40 8).eval (head.envAt k g d))
    (h28 : g' 28 = (Sym.load 7 48 8).eval (head.envAt k g d))
    (h43 : g' 43 = v43S.eval (head.envAt k g d)) (h44 : g' 44 = v44S.eval (head.envAt k g d))
    (h30 : g' 30 = g 30) : VG x g' := by
  have hv := head_view (k := k) hx hP
  obtain ⟨⟨-, -, h22, h23, -, -⟩, hlo, hhi, -, hmo, -, -⟩ := hP
  let env := head.envAt k g d
  have hmap := hx.capture
  have hb6 : env.regions[6]? = some (x.c.view, 24) := by show some (g 22, 24) = _; rw [h22]
  have hb7 : env.regions[7]? = some (x.c.cap, 56) := by show some (g 23, 56) = _; rw [h23]
  have hout : env.load 6 0 8 = x.c.out :=
    load_at hb6 (BitVec.add_zero _) (hmo.word hx view_mem (o := 0) (by simp) (BitVec.add_zero _)
      hmap.2.2.2.2.1)
  have cw : ∀ (o : Nat) (a w : BitVec 64), o + 8 ≤ 56 → x.c.cap + BitVec.ofNat 64 o = a →
      KeccakF.WordAt x.m0.dmem a w → env.load 7 o 8 = w := fun o a w ho ha hw ↦
    load_at hb7 ha (hmo.word hx cap_mem (o := o) ho ha hw)
  rw [← h30] at hlo hhi
  exact ⟨h24.trans (cw 0 _ _ (by decide) (BitVec.add_zero _) hmap.2.2.2.2.2.2.2.1),
    h25.trans (cw 8 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.1),
    h26.trans (cw 16 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.1),
    h27.trans (cw 40 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.2.2.2.1),
    h28.trans (cw 48 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    h34.trans (cw 24 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.2.1),
    h35.trans (cw 32 _ _ (by decide) rfl hmap.2.2.2.2.2.2.2.2.2.2.2.1),
    h43.trans (v43_eval hx.outLen_lt (hx.tile_le hhi hlo) hv.1 hv.2 h30.symm),
    h44.trans (v44_eval hx.chunk_lt hout hv.1 h30.symm)⟩

/-- **The head to a tile's start** (`.L…_13`). -/
theorem head_c98 (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) head (Ph x) g st (rtRel x.Rel)) {S : SState} {st' : MachineState}
    (hok : edgeOk2 σ98 head c98 9 S [(0, 24, 120)] = true)
    (hm : Match (head.envAt k (gD x g) st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 98)) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g' st' (rtRel x.Rel) := by
  have hA' := head_gD hA
  have hP := hA'.p
  obtain ⟨⟨h20, h21, h22, h23, h29, h41, ht⟩, hlo, hhi, hdone, hmo, hrt, hdf⟩ := hP
  let env := head.envAt k (gD x g) st.data
  let g' := gOf σ98 env
  refine ⟨g', ?_⟩
  have hwi : writesWithin S [(0, 24, 120)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA'.wf
  have hW := hm.sameOutside_within hA'.wf hwi
  have hWs : ∀ a, InLim env [(0, 24, 120)] a → scratchRet x.m0 x.n a := fun a h ↦
    (hx.frameLim (c := head) rfl (g17_eq hA') (by decide) h).1
  have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA'.kept.trans hk
  have hmo' := hmo.trans hx hW fun a h ↦ .inl (hWs a h)
  have e17 : g' 17 = x.fb := (g17_eq hA' : gD x g 17 = x.fb)
  have e30 : g' 30 = gD x g 30 := rfl
  have hVG : VG x g' := head_VG hx hA'.p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hP' : PT x g' st'.data :=
    ⟨⟨⟨h20, h21, h22, h23, h29, h41, ht⟩, hlo, hhi,
      hdone.trans hx (Nat.le_of_lt hhi) hW fun a h ↦ .inl (hWs a h), hmo', hrt.trans hx hk hW hWs,
      hm.df.trans hdf⟩, hVG⟩
  refine hA'.next (S := S) (B := c98) (σ := σ98) (p := 9) (lim := [(0, 24, 120)]) hm hpc hok
    (fresh98 hx ⟨h20, h21, h22, h23, h29, h41, ht⟩ hVG e17 hk')
    (fun q hq ↦ aliasesV_eval (c := c98) (g' := g') hx rfl ⟨h20, h21, h22, h23, h29, h41, ht⟩ hVG hmo' q hq)
    (fun q hq ↦ by simp [c98, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) head98_cov (H' := Hh x g') fun a h ↦ by
      unfold Hh at h ⊢; rwa [e30]) hP'

end

end ProverX64V3Clmul.Ntt.Transpose
