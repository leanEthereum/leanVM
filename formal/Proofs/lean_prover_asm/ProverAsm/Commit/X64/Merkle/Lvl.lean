module

public import ProverAsm.Commit.X64.Merkle.Keep

/-!
# `MerkleBuilder::new`'s levels

The symbolic values of the levels' loop as numbers: the top level `lzcnt N ^ 63` (`topS`), level `j`'s
nodes `N >> j` (`toNat_shrN`), its units `ceil((N >> j) / 1024)` (`unitsS`); a zero test
`x & x == 0` (`andSelf_eval`). The box's slot of a level as a born region (`slot_fresh`), and a block a
call handed out apart from a live one (`apart_new`).
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- The top level, `lzcnt N ^ 63` in 32 bits. -/
def topS : Sym := .bin .xor .W32 (.un .trunc .W32 (.var 31)) (.lit 63)

/-- The units of the nodes `a`: `(a >> 10) + 1 - (a & 1023 < 1)`. -/
def unitsS (a : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 a (.lit 10)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 a) (.lit 1023)) (.lit 1)) (.lit 1) (.lit 0))

/-- The units' bytes. -/
def bytesU (a : Sym) : Sym := .bin .mul .W64 (unitsS a) (.lit 8)

/-- Level `j`'s nodes, `N >> j`. -/
def shrN (j : Sym) : Sym := .bin .shr .W64 (.var 4) j

end

public section

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem xor63 : ∀ c < 64, c ^^^ 63 = 63 - c := by decide

/-- **The top level.** -/
theorem toNat_topS {kk : Nat} (hk : kk ≤ 63) (h : ((Sym.var 31).eval env).toNat = 63 - kk) :
    (topS.eval env).toNat = kk := by
  show (ext .W32 (low .W32 (ext .W32 (low .W32 (env.vars 31))) ^^^ low .W32 (BitVec.ofNat 64 63))).toNat = _
  rw [toNat_ext, BitVec.toNat_xor, toNat_low, toNat_ext, toNat_low, toNat_low]
  have h' : (env.vars 31).toNat = 63 - kk := h
  simp only [Width.bits]
  rw [h', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    show 63 % 2 ^ 64 % 2 ^ 32 = 63 by rfl, xor63 _ (by omega)]
  omega

/-- **Level `j`'s nodes.** -/
theorem toNat_shrN {j : Sym} (hj : (j.eval env).toNat < 64) :
    ((shrN j).eval env).toNat = (env.vars 4).toNat >>> (j.eval env).toNat := by
  show (ext .W64 (low .W64 (env.vars 4) >>> shiftCount .W64 (j.eval env))).toNat = _
  rw [low_W64, ext_W64, BitVec.toNat_ushiftRight]
  congr 1
  unfold shiftCount shiftMask
  rw [toNat_low, show (0x3f : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Width.bits]
  omega

/-- **The units** of the nodes `a`: `ceil(a / 1024)`. -/
theorem toNat_unitsS (a : Sym) : ((unitsS a).eval env).toNat = ((a.eval env).toNat + 1023) / 1024 := by
  have hv := (a.eval env).isLt
  have e1 : ((Sym.bin .shr .W64 a (.lit 10)).eval env).toNat = (a.eval env).toNat / 1024 := by
    show (ext .W64 (low .W64 (a.eval env) >>> shiftCount .W64 (BitVec.ofNat 64 10))).toNat = _
    rw [low_W64, ext_W64, BitVec.toNat_ushiftRight, show shiftCount .W64 (BitVec.ofNat 64 10) = 10 by decide,
      Nat.shiftRight_eq_div_pow]
  have e2 : ((Sym.bin .sub .W64 (.bin .shr .W64 a (.lit 10)) (.lit 18446744073709551615)).eval env).toNat =
      (a.eval env).toNat / 1024 + 1 := by
    show (ext .W64 (low .W64 ((Sym.bin .shr .W64 a (.lit 10)).eval env) -
      low .W64 (BitVec.ofNat 64 18446744073709551615))).toNat = _
    rw [low_W64, low_W64, ext_W64, BitVec.toNat_sub, e1, BitVec.toNat_ofNat]
    omega
  have e3 : (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 a) (.lit 1023)) (.lit 1)).eval env =
      decide ((a.eval env).toNat % 1024 = 0) := by
    show (low .W64 (ext .W32 (low .W32 (ext .W32 (low .W32 (a.eval env))) &&& low .W32 (BitVec.ofNat 64 1023)))).ult
      (low .W64 (BitVec.ofNat 64 1)) = _
    rw [low_W64, low_W64, BitVec.ult, toNat_ext, BitVec.toNat_and, toNat_low, toNat_ext, toNat_low, toNat_low,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    rw [show 1023 % 2 ^ 64 % 2 ^ 32 = 2 ^ 10 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.reducePow, Nat.reduceMod, decide_eq_decide]
    omega
  show (ext .W64 (low .W64 ((Sym.bin .sub .W64 (.bin .shr .W64 a (.lit 10)) (.lit 18446744073709551615)).eval env) -
    low .W64 (if (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 a) (.lit 1023)) (.lit 1)).eval env
      then (Sym.lit 1).eval env else (Sym.lit 0).eval env))).toNat = _
  have l1 : ((Sym.lit 1).eval env).toNat = 1 := rfl
  have l0 : ((Sym.lit 0).eval env).toNat = 0 := rfl
  rw [e3, low_W64, low_W64, ext_W64]
  split
  · rename_i hc
    have h : (a.eval env).toNat % 1024 = 0 := by simpa using hc
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e2, l1]; omega), e2, l1]
    omega
  · rename_i hc
    have h : ¬(a.eval env).toNat % 1024 = 0 := by simpa using hc
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e2, l0]; omega), e2, l0]
    omega

/-- **The units' bytes.** -/
theorem toNat_bytesU (a : Sym) : ((bytesU a).eval env).toNat = 8 * (((a.eval env).toNat + 1023) / 1024) := by
  have hv := (a.eval env).isLt
  show (ext .W64 (low .W64 ((unitsS a).eval env) * low .W64 (BitVec.ofNat 64 8))).toNat = _
  rw [low_W64, low_W64, ext_W64, BitVec.toNat_mul, toNat_unitsS, BitVec.toNat_ofNat]
  omega

/-- **A zero test** `a & a == 0`. -/
theorem andSelf_eval (a : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = (a.eval env == 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply]

/-- An equality in 32 bits. -/
theorem eq32_iff (a b : Sym) : (SBool.cmp .eq .W32 a b).eval env = true ↔
    (a.eval env).toNat % 2 ^ 32 = (b.eval env).toNat % 2 ^ 32 := by
  show (low .W32 (a.eval env) == low .W32 (b.eval env)) = true ↔ _
  rw [beq_iff_eq, ← BitVec.toNat_inj, toNat_low, toNat_low]

/-- A negated condition. -/
theorem not_eval (c : SBool) : (SBool.not c).eval env = !(c.eval env) := rfl

omit [Kraken.Labels] in
theorem units_pos {nl j : Nat} (h : 1 ≤ nl >>> j) : 0 < unitsOf nl j := by
  unfold unitsOf
  omega

omit [Kraken.Labels] in
/-- `2^K >> j`, `j ≤ K`. -/
theorem pow_shr {K j : Nat} (h : j ≤ K) : 2 ^ K >>> j = 2 ^ (K - j) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_div h (by decide)]

omit [Kraken.Labels] in
/-- Level `j`'s nodes, `j` at most the top level: at least one. -/
theorem nodes_pos {kk j : Nat} (h : j ≤ kk) : 1 ≤ 2 ^ kk >>> j := by
  rw [pow_shr h]
  exact Nat.one_le_two_pow

omit [Kraken.Labels] in
/-- The nodes' buffer of a tree with leaves has a node. -/
theorem lenOf_pos {n : Nat} (h : 1 ≤ n) : 0 < lenOf n := by
  unfold lenOf cutOf
  rw [Nat.shiftRight_eq_div_pow]
  split <;> simp <;> omega

omit [Kraken.Labels] in
/-- The nodes' buffer's bytes, a power of two of leaves. -/
theorem lenOf_pos32 {nl : Nat} (h : ∃ kk, nl = 2 ^ kk ∧ kk ≤ 62) : 0 < 32 * lenOf nl := by
  obtain ⟨kk, rfl, -⟩ := h
  have := lenOf_pos (n := 2 ^ kk) Nat.one_le_two_pow
  omega

end

public section

variable [Host] {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData} {nl rw dw lw : Nat}

omit [Host] in
/-- The bytes of `(b2, n2)`, all `Ent`, and the bytes `o .. o + n` of an allocated block are apart. -/
theorem apart_blk_ent {σ : RtState} {b : BitVec 64} {nb : Nat} (hb : Blk σ0 m0 σ b nb) {o n : Nat}
    (hon : o + n ≤ nb) (hn : 0 < n) {b2 : BitVec 64} {n2 : Nat} (hn2 : 0 < n2)
    (he : ∀ i < n2, Ent Srt σ0 m0 (b2 + BitVec.ofNat 64 i)) :
    Apart (b + BitVec.ofNat 64 o) n b2 n2 := by
  have hw := hb.noWrap
  unfold NoWrap at hw
  have ho : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  by_contra hna
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hna
  rw [ho] at h1 h2
  have ea : b2 + BitVec.ofNat 64 (a.toNat - b2.toNat) = b + BitVec.ofNat 64 (a.toNat - b.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
  exact ent_not_blk hb (by omega) (ea ▸ he _ (by omega))

/-- **The box's slot of level `j`** is a born region of a cut with the regions `rsL`. -/
theorem slot_fresh (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {g : Nat → BitVec 64}
    (hfix : Fixed m0 608 g) (hgot : GotG g) {B : Cut2} (hB : B.rs = rsL) (hborn : B.born = [6])
    {σ : RtState} {d : MachineData} (hf : RtF rt σ0 m0 σ d.dmem) (hbox : Box σ0 m0 nl σ g) {j : Nat}
    (hj : j < kOf nl + 1) (h42 : g 42 = g 30 + BitVec.ofNat 64 (16 * j)) :
    Fresh2 m0 d (Out Srt σ0 m0) B g 6 := by
  have hw := hbox.blk.noWrap
  unfold NoWrap at hw
  intro r hr b n hb
  rw [Cut.regions_get, hB] at hb
  rcases r with _ | _ | _ | _ | _ | _ | _ | r
  all_goals first | omega | simp [rsL, rs0] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have haddr : ∀ i < 16, g 42 + BitVec.ofNat 64 i = g 30 + BitVec.ofNat 64 (16 * j + i) := fun i hi => by
    rw [h42, addr_add]
  refine ⟨fun i hi => ?_, ?_, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (hborn ▸ List.mem_singleton_self 6) h,
    fun _ i hi => ?_⟩
  · rw [haddr i hi]
    exact hf.mapped _ hbox.blk.live (16 * j + i) (by omega)
  · unfold NoWrap
    rw [h42, toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [Cut.regions, hB] at hb2
    have hrs : ∀ r2 < 6, (rsL.map fun p => (g p.1, p.2))[r2]? = (rs0.map fun p => (g p.1, p.2))[r2]? :=
      fun r2 h => by rw [rsL, List.map_append, List.getElem?_append_left (by simpa [rs0] using h)]
    have h6 : r2 < 6 := by
      rcases r2 with _ | _ | _ | _ | _ | _ | _ | r2
      all_goals first | omega | simp [rsL, rs0] at hb2
    have he : ∀ i < n2, Ent Srt σ0 m0 (b2 + BitVec.ofNat 64 i) := fun i hi =>
      ent_rs0 hpre hS hfix hgot (r := r2) (by rw [← hrs r2 h6]; exact hb2) hi
    have hn2 : 0 < n2 := by
      rcases r2 with _ | _ | _ | _ | _ | _ | r2
      all_goals first | omega | (simp [rsL, rs0] at hb2; obtain ⟨-, rfl⟩ := hb2; decide)
    rw [h42]
    exact apart_blk_ent hbox.blk (by omega) (by decide) hn2 he
  · rw [haddr i hi]
    rcases hbox.blk.bytes (16 * j + i) (by omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

omit [Host] in
/-- **A block a call handed out is apart from a block live before it.** -/
theorem apart_new [Kraken.Labels] {σ σ' : RtState} {d1 d2 : MachineData} {G : BitVec 64 → Prop} {Sr : Nat}
    {p : BitVec 64} {n : Nat} (hH : Handed Sr σ σ' G d1 d2 p n) (hG : ∀ a, ¬G a) (hn : 0 < n)
    (hf : RtF rt σ0 m0 σ d1.dmem) {b : BitVec 64} {nb : Nat} (hlive : (b, nb) ∈ σ.live) (hnb : 0 < nb)
    (hwb : NoWrap b nb) : Apart p n b nb := by
  have hw := hH.2.1
  unfold NoWrap at hw hwb
  by_contra hna
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hnb hna
  have ep : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have eb : b + BitVec.ofNat 64 (a.toNat - b.toNat) = a :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hown := hf.apart.1 _ hlive (a.toNat - b.toNat) (by omega)
  have hmap := hf.mapped _ hlive (a.toNat - b.toNat) (by omega)
  rw [eb] at hown hmap
  rcases (hH.2.2 _ (show a.toNat - p.toNat < n by omega)).1 with h | h | h
  · exact hown (ep ▸ h)
  · rw [ep] at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  · exact hG _ h

omit [Host] in
/-- **`calloc`'s block**: the runtime after the call, its live blocks kept, and the block zero or a
zero block the run allocated, apart from every block live before the call. -/
theorem cal_of [Kraken.Labels] {σ σ' : RtState} {d1 d2 : MachineData} {p : BitVec 64} {n : Nat}
    (hf : RtF rt σ0 m0 σ d1.dmem) (hk : KeptOff σ0.own m0.dmem d1.dmem)
    (hal : Allocated rt Srt σ σ' d1 d2 p n (MallocAligned n))
    (hz : p ≠ 0 → n < 2 ^ 64 ∧ BytesAt d2.dmem p (List.replicate n 0)) (hn : 0 < n) :
    RtF rt σ0 m0 σ' d2.dmem ∧ KeepsLive σ σ' ∧
      (p = 0 ∨ (Blk σ0 m0 σ' p n ∧ BytesAt d2.dmem p (List.replicate n 0) ∧
        ∀ b nb, (b, nb) ∈ σ.live → 0 < nb → NoWrap b nb → Apart p n b nb)) := by
  rcases hal.2 with ⟨h0, hlive⟩ | ⟨hne, hH, -, hlive⟩
  · exact ⟨rtF_post hf hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_eq hlive) (new_eq hlive), keeps_eq hlive, .inl h0⟩
  · have hblk := blk_alloc hf hk hH hn hlive
    exact ⟨rtF_post hf hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_cons hlive) (new_cons hlive hblk), keeps_cons hlive,
      .inr ⟨hblk, (hz hne).2, fun _ _ hb hnb hw => apart_new hH (fun _ h => h) hn hf hb hnb hw⟩⟩

omit [Host] in
/-- The frame's offset `40` is 16-aligned (the entry RSP is 8 above a multiple of 16). -/
theorem align40 [Kraken.Labels] {env : Env} (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 ≤ S) {b : BitVec 64}
    (h0 : env.regions[0]? = some (b, 616)) (hb : b = rspOf m0 - BitVec.ofNat 64 608) :
    ((Sym.bin .and .W64 (.ptr 0 40) (.lit 15)).eval env).toNat < 1 := by
  have h16 := NewPre.rsp16 hpre
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hbn := toNat_base (m := m0) (by omega)
  show (ext .W64 (low .W64 (env.base 0 + BitVec.ofInt 64 (40 : Nat)) &&& low .W64 (BitVec.ofNat 64 15))).toNat < 1
  rw [low_W64, low_W64, ext_W64, Env.base_eq h0, ofInt_lit, BitVec.toNat_and, hb,
    toNat_add_ofNat _ _ (by rw [hbn]; omega), hbn, BitVec.toNat_ofNat,
    show 15 % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end ProverAsm.Commit.X64.Merkle
