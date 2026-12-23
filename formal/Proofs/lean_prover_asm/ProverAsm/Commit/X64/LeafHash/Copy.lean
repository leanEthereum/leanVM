module

public import ProverAsm.Commit.X64.LeafHash.Head
public import ProverAsm.Commit.X64.LeafHash.Digest

/-!
# `LeafHasher::hash`: a row's tail copied into its slot

The loop's predicates past its head: `PX` after the `div` of tile `t`'s rows, `PI` in the inner
loop (pair `j`, `f` slots filled), `PF` with the tile's slots filled, `PH` after its digests.

`copy_call`: a call of `memcpy` that copies the last `kept` bytes of row `t * pt + s` into slot `s`
of the tile fills that slot and keeps the rest of `Mem`. Every address is decided by its number: the
stack below the entry RSP holds the callees' scratch stack (below the frame's base), the words below
the tile (`wLim`) and the tile; the rows and the digests are apart from it.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

section
variable [Host]

/-- The ghosts after the `div` of tile `t`'s rows: its rows' count (ghosts 58 and 62). -/
def GX (c : Call) (g : Nat → BitVec 64) (t : Nat) : Prop :=
  t < c.nt ∧ GL c g t ∧ g 58 = BitVec.ofNat 64 (c.nr t) ∧ g 62 = BitVec.ofNat 64 (c.nr t)

/-- After the `div` of tile `t`'s rows: no slot filled yet. -/
def PX (c : Call) (t : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  GX c g t ∧ Mem c d (t * c.pt) t 0

/-- The inner loop's ghosts at pair `j`: the slots (63), the slots in pairs (64), slot `2j` (61),
its destination less `image` (59), its row's offset (60). -/
structure GI (c : Call) (g : Nat → BitVec 64) (t j : Nat) : Prop where
  n63 : g 63 = BitVec.ofNat 64 (c.nr t)
  n64 : g 64 = BitVec.ofNat 64 (c.nr t / 2 * 2)
  lt : 2 * j + 2 ≤ c.nr t
  slot : g 61 = BitVec.ofNat 64 (2 * j)
  dst : g 59 = c.tile + BitVec.ofNat 64 (2 * j * c.img) - BitVec.ofNat 64 c.kept
  src : g 60 = BitVec.ofNat 64 (2 * j * c.rb)

/-- In the inner loop at pair `j`, `f` slots filled. -/
def PI (c : Call) (t j f : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  GX c g t ∧ GI c g t j ∧ Mem c d (t * c.pt) t f

/-- The tile's slots filled. -/
def PF (c : Call) (t : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  GX c g t ∧ Mem c d (t * c.pt) t (c.nr t)

/-- After the tile's digests: those of its rows written. -/
def PH (c : Call) (t : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  t < c.nt ∧ GL c g t ∧ Mem c d (t * c.pt + c.nr t) t 0

end

end

public section

/-! ## Addresses by their numbers -/

/-- The calls with no results: the ghosts as they were. -/
theorem gC_empty [Kraken.Labels] {env : Env} {d : MachineData} : gC [] [] [] env d = env.vars := rfl

section
variable [Host] {k : Nat} {c : Call} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The numbers of the frame and the tile. -/
theorem Pre.nums (hpre : Pre c) :
    c.base.toNat = (rspOf c.m0).toNat - fsz ∧ c.tile.toNat = (rspOf c.m0).toNat - fsz + 208 ∧
      (stackOf c.m0 c.n).toNat = (rspOf c.m0).toNat - c.n ∧ fsz + c.S ≤ c.n ∧ c.n ≤ (rspOf c.m0).toNat ∧
      (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hb : c.base.toNat = (rspOf c.m0).toNat - fsz := hfb
  refine ⟨hb, ?_, hst, ?_, hle, hlt⟩
  · rw [toNat_add_ofNat _ _ (by omega), hb]
  · have := Nat.le_max_right (hashManyStack c.S) c.S
    omega

/-- The callee's scratch stack, entered from the frame's base, by its numbers. -/
theorem Pre.scratch_toNat (hpre : Pre c) {d : MachineData} (hrsp : rspOf d = c.base) {a : BitVec 64}
    (h : scratch d c.S a) : c.base.toNat - c.S ≤ a.toNat ∧ a.toNat < c.base.toNat := by
  obtain ⟨hb, -, -, hS, hn, hR8⟩ := hpre.nums
  have hfs : fsz = 16640 := rfl
  unfold scratch at h
  rw [hrsp] at h
  have hSl : c.S < 2 ^ 64 := by omega
  have hsub : (c.base - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSl]
    omega
  have hnw : NoWrap (c.base - BitVec.ofNat 64 c.S) c.S := by
    unfold NoWrap
    rw [hsub]
    omega
  have := InRange.toNat hnw h
  rw [hsub] at this
  omega

omit [Host] in
/-- The words below the tile, by their numbers. -/
theorem wLim_toNat {E : Env} (hb : E.regions[0]? = some (c.base, fsz + 8)) {a : BitVec 64}
    (h : InLim E wLim a) : c.base.toNat ≤ a.toNat ∧ a.toNat < c.base.toNat + 208 := by
  obtain ⟨p, hp, b, sz, hbr, h1, h2⟩ := h
  rw [List.mem_singleton] at hp
  subst hp
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, -⟩ := hbr
  simp only at h1 h2
  omega

/-- A buffer apart from the stack, by its numbers. -/
theorem Pre.buf_toNat (hpre : Pre c) {a : BitVec 64} {len i : Nat} (h : BufAt c.m0 c.n a len)
    (hi : i < len) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i ∧
      ((a + BitVec.ofNat 64 i).toNat < (rspOf c.m0).toNat - c.n ∨
        (rspOf c.m0).toNat + 8 ≤ (a + BitVec.ofNat 64 i).toNat) := by
  obtain ⟨-, -, hst, -, hn, -⟩ := hpre.nums
  have hnw := h.2.1
  have hap := h.2.2
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [hst] at hap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A call of `memcpy` into slot `s`**: the last `kept` bytes of row `t * pt + s` there, the rest
of `Mem` kept; then `B`, the ghosts as they were. -/
theorem copy_call (hpre : Pre c) (hs : Stg c) (hr : Run c tr)
    {A B : Cut2} (hAr : A.rs = entry.rs) (hBr : B.rs = entry.rs) (hAb : A.born = [])
    (hAd : A.dirty = [(0, 0, fsz)]) (hBd : B.dirty = [(0, 0, fsz)]) (hBa : B.aliases = [])
    (hBb : B.bounds = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out NoH A P g st) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    (hok : callOk2 [] [] [] A B 4 S wLim tileLim [] = true) (hw : writesWithin S wLim = true)
    (hsp : S.reg .rsp = some (.ptr 0 0))
    {done t s : Nat} (hmem : Mem c st.data done t s) (hdone : done ≤ c.count) (ht : t < c.nt)
    (hsn : s < c.nr t)
    (hdi : reg st1.data .rdi = c.tile + BitVec.ofNat 64 (s * c.img + (c.img - c.kept)))
    (hsi : reg st1.data .rsi = c.rows + BitVec.ofNat 64 ((t * c.pt + s) * c.rb + (c.rb - c.kept)))
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 c.kept)
    (hP : ∀ d, Mem c d done t (s + 1) → P' g d) :
    Eventually tr (fun st2 => At2 k c.m0 fsz c.Out NoH B P' g st2) st1 := by
  have h17 := base17 hA
  have hb0 := region0 (A := A) (k := k) (d := st.data) hAr h17
  obtain ⟨hbN, htN, hstN, hSn, hnR, hR8⟩ := hpre.nums
  have hfs : fsz = 16640 := rfl
  have hkpos : 0 < c.kept := Nat.lt_min.mpr ⟨hs.img, hs.rb⟩
  have hkI := c.kept_le_img
  have hkR := c.kept_le_rb
  have hnr : c.nr t ≤ c.pt := c.nr_le
  have hpt := c.pt_le
  have hpm := c.perTile_mul
  have hlc := hs.lt_count ht
  have hsl : s * c.img + c.img ≤ 16384 := by
    have := Nat.mul_le_mul_right c.img (show s + 1 ≤ c.perTile by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hrow : (t * c.pt + s) * c.rb + c.rb ≤ c.rowsLen := by
    have : t * c.pt + s + 1 ≤ c.count := by unfold Call.nr at hsn; omega
    have := Nat.mul_le_mul_right c.rb this
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [hs.rows]
    exact this
  have hkN : (BitVec.ofNat 64 c.kept).toNat = c.kept := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrnw := hpre.bufRows.2.1
  unfold NoWrap at hrnw
  have hdN : (c.tile + BitVec.ofNat 64 (s * c.img + (c.img - c.kept))).toNat =
      c.tile.toNat + (s * c.img + (c.img - c.kept)) := toNat_add_ofNat _ _ (by omega)
  have hsN : (c.rows + BitVec.ofNat 64 ((t * c.pt + s) * c.rb + (c.rb - c.kept))).toNat =
      c.rows.toNat + ((t * c.pt + s) * c.rb + (c.rb - c.kept)) := toNat_add_ofNat _ _ (by omega)
  have hrsp : rspOf st1.data = c.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hk0 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hsameW := hm.sameOutside_within hA.wf hw
  have hFr1 : c.Fr st1.data := hpre.fr_walk hb0 hmem.fr (lim := wLim) (fun q hq => by
    rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) hsameW
  have hap := hpre.bufRows.2.2
  unfold Apart at hap
  rw [hstN] at hap
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data c.S ∧ st1.data.df = false := by
    refine ⟨⟨hpre.stackOk_callee hk0 hrsp 0 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hpre.stackOk_callee hk0 hrsp c.S (Nat.le_max_right _ _), hm.df.trans hmem.df⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx, hkN]
      intro j hj
      rw [addr_add]
      have := toNat_add_ofNat c.tile (s * c.img + (c.img - c.kept) + j) (by omega)
      exact hk0 _ (hpre.stack_mapped (by rw [this]; omega) (by rw [this]; omega))
    · show Mapped _ (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hsi, hdx, hkN]
      intro j hj
      rw [addr_add]
      exact hk0 _ (hpre.bufRows.1 _ (by omega))
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx, hkN]; unfold NoWrap; rw [hdN]; omega
    · show NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hsi, hdx, hkN]; unfold NoWrap; rw [hsN]; omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hdi, hsi, hdx, hkN]; unfold Apart; rw [hdN, hsN]; omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hdi, hdx, hkN, hrsp]; unfold Apart; rw [hdN]; omega
  -- `memcpy`'s accesses: its stack, the row's tail it reads, the slot it writes.
  have hRd : ∀ q, InRange (reg st1.data .rsi) (reg st1.data .rdx).toNat q ∨ scratchRet st1.data c.S q →
      c.Rd q := fun q h => h.elim
    (fun h => by
      rw [hsi, hdx, hkN] at h
      exact rd_of_rows h (by rw [hsN]; omega) (by rw [hsN]; omega))
    fun h => .inl (hpre.callee_wr hrsp hpre.scratch_le h)
  have hWr : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q ∨ scratch st1.data c.S q →
      c.Wr q := fun q h => h.elim
    (fun h => by
      rw [hdi, hdx, hkN] at h
      exact hpre.wr_of_frame h (by rw [hdN, htN]; omega) (by rw [hdN, htN]; omega))
    fun h => hpre.callee_wr hrsp hpre.scratch_le (scratchRet_of_scratch h)
  refine Eventually.monoR (At2.callR hA hm hpc hr.mc ⟨hPc.1, hPc.2.1, hPc.2.2, hRd, hWr⟩ hi
    (B := B) (H' := NoH) (P' := P')
    (σ := []) (res := []) (resM := []) (p := 4) (lim := wLim) (clim := tileLim) (cp := [])
    (Rc := scratch st1.data c.S) hok fun st2 hq => ?_) fun st2 h => h
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hscr⟩, hkept⟩, hdf2⟩ := hq
  have hdst : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a →
      c.tile.toNat + (s * c.img + (c.img - c.kept)) ≤ a.toNat ∧
        a.toNat < c.tile.toNat + (s * c.img + (c.img - c.kept)) + c.kept := fun a h => by
    rw [hdi, hdx, hkN] at h
    have := InRange.toNat (by unfold NoWrap; rw [hdN]; omega) h
    rw [hdN] at this
    exact this
  -- A byte off the scratch stack, the copy's bytes and the words below the tile is as before.
  have keep : ∀ a, ¬(c.base.toNat - c.S ≤ a.toNat ∧ a.toNat < c.base.toNat) →
      ¬(c.tile.toNat + (s * c.img + (c.img - c.kept)) ≤ a.toNat ∧
        a.toNat < c.tile.toNat + (s * c.img + (c.img - c.kept)) + c.kept) →
      ¬(c.base.toNat ≤ a.toNat ∧ a.toNat < c.base.toNat + 208) →
      st2.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 h3 => by
    rw [hscr a fun h => h1 (hpre.scratch_toNat hrsp h), hso a fun h => h2 (hdst a h),
      hsameW a fun h => h3 (wLim_toNat hb0 h)]
    rfl
  -- A byte of the tile.
  have htile : ∀ x < 16384, (c.tile + BitVec.ofNat 64 x).toNat = c.tile.toNat + x := fun x hx =>
    toNat_add_ofNat _ _ (by omega)
  -- A slot's byte other than the copy's.
  have hslot : ∀ s' < c.perTile, ∀ b < c.img, s' ≠ s ∨ b < c.img - c.kept →
      st2.data.dmem.get? (c.tile + BitVec.ofNat 64 (s' * c.img + b)) =
        st.data.dmem.get? (c.tile + BitVec.ofNat 64 (s' * c.img + b)) := fun s' hs' b hb hne => by
    have h1 := Nat.mul_le_mul_right c.img (show s' + 1 ≤ c.perTile by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hx := htile (s' * c.img + b) (by omega)
    refine keep _ (by rw [hx]; omega) ?_ (by rw [hx]; omega)
    rw [hx]
    rcases Nat.lt_trichotomy s' s with h | rfl | h
    · have := Nat.mul_le_mul_right c.img (show s' + 1 ≤ s by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · rcases hne with h | h
      · exact absurd rfl h
      · omega
    · have := Nat.mul_le_mul_right c.img (show s + 1 ≤ s' by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  have hpI : 0 < c.img := hs.img
  refine ⟨⟨fun a ha => ?_, fun a h => .inl (hpre.scratch_out hrsp h),
    fun r b n hr j hj h => hA.outer r b n hr (by rw [hAb]; simp) j hj (hpre.scratch_out hrsp h),
    hkept, hsaved.1⟩, (fun cc hc => by cases hc), fresh2_none (by rw [hBr]; decide),
    (fun q hq => by rw [hBa] at hq; cases hq), (fun q hq => by rw [hBb] at hq; cases hq),
    fun a h => .inl (by
      rw [hBd]
      exact inLim_frame (by rw [hb0, region0 (A := B) (k := k) (g := gC [] [] [] (A.envAt k g st.data) st2.data)
          (d := st2.data) hBr h17])
        (fun q hq => by
          rw [hAd] at hq
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩)
        (h.elim id False.elim)), hP _ ⟨hdf2, fun a ha => ?_, fun s' hs' b hb => ?_,
          fun s' hs' b hb => ?_, fun j hj => ?_⟩⟩
  · -- The callee's frame: its scratch stack and the copy, in the tile.
    rw [hscr a fun h => ha (.inr (.inl h)), hso a fun h => ha (.inl (inLim_tile hpre hb0
      (inRange_of_toNat (by have := hdst a h; omega) (by have := hdst a h; omega))))]
  · -- `Fr`: the scratch stack, the words below the tile and the copy are the stack's.
    rw [← hFr1 a ha]
    by_cases h1 : c.base.toNat - c.S ≤ a.toNat ∧ a.toNat < c.base.toNat
    · exact absurd (.inr (inRange_of_toNat (by rw [hstN]; omega) (by rw [hstN]; omega))) ha
    by_cases h2 : c.tile.toNat + (s * c.img + (c.img - c.kept)) ≤ a.toNat ∧
        a.toNat < c.tile.toNat + (s * c.img + (c.img - c.kept)) + c.kept
    · exact absurd (.inr (inRange_of_toNat (by rw [hstN]; omega) (by rw [hstN]; omega))) ha
    rw [hscr a fun h => h1 (hpre.scratch_toNat hrsp h), hso a fun h => h2 (hdst a h)]
  · -- A slot's zeros.
    rw [hslot s' hs' b (by omega) (.inr hb)]
    exact hmem.zero s' hs' b hb
  · -- The slots filled: the earlier ones as they were, slot `s` the copy.
    rcases Nat.lt_or_ge s' s with h | h
    · rw [Nat.add_assoc, hslot s' (by omega) (c.img - c.kept + b) (by omega) (.inl (by omega)),
        ← Nat.add_assoc]
      exact hmem.fill s' h b hb
    · have hss : s' = s := by omega
      subst hss
      have hx := htile (s' * c.img + (c.img - c.kept) + b) (by omega)
      have hlen : b < (bytesOf st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat).length := by
        rw [length_bytesOf, hdx, hkN]; exact hb
      have hby := hbytes b hlen
      rw [getElem_bytesOf, hdi, addr_add] at hby
      rw [hscr _ fun h => by have := hpre.scratch_toNat hrsp h; rw [hx] at this; omega, hby, hsi,
        addr_add]
      have hrb := hpre.buf_toNat hpre.bufRows (i := (t * c.pt + s') * c.rb + (c.rb - c.kept) + b)
        (by omega)
      have hr : st1.data.dmem.get? (c.rows + BitVec.ofNat 64
          ((t * c.pt + s') * c.rb + (c.rb - c.kept) + b)) = c.m0.dmem.get? (c.rows + BitVec.ofNat 64
          ((t * c.pt + s') * c.rb + (c.rb - c.kept) + b)) :=
        hFr1 _ fun h => h.elim (fun h => Apart.not_inRange hpre.apOR.symm hpre.bufRows.2.1
          hpre.bufOut.2.1 (by omega) h) fun h => by
            have := InRange.toNat (by unfold NoWrap; rw [hstN]; omega) h
            rw [hstN] at this
            omega
      rw [hr]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpre.bufRows.1 ((t * c.pt + s') * c.rb + (c.rb - c.kept) + b) (by omega))
      rw [hv]
      rfl
  · -- The digests as they were.
    have hj' : j < 32 * c.count := by
      rw [length_leafDigests] at hj
      have := Nat.mul_le_mul_left 32 hdone
      omega
    have ho := hpre.buf_toNat hpre.bufOut hj'
    rw [keep (c.out + BitVec.ofNat 64 j) (by omega) (by omega) (by omega)]
    exact hmem.out j hj

end

end

end ProverAsm.Commit.X64.LeafHash
