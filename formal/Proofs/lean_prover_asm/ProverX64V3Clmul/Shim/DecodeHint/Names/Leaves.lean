module

public import ProverX64V3Clmul.Shim.DecodeHint.Names.Kit

/-!
# `decode_hint`'s name arms: the leaves after `string_of`

At `strRet` (`StrP`) `string_of`'s result is `ALLOC_FAILED` or the name's `String`
(`StrOut`). `str_failed`: the capacity all ones, `ALLOC_FAILED` at `out`. Else, a word not below
`2^32`: `BAD_INPUT` at `out`, the name's block freed (`str_bad_ret`, none; `str_bad_free`, the tail
call of `free`). Else `name_chk`: the hint at `chk`, the name's `Vec` (`name_vec`) its block
(`name_blk`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt namesRegions)
open ProverAsm.Model.End (fieldOf vecBlock)
open ProverAsm.Model.End.Repr (VecBody elemAddr)
open ProverAsm.Commit.X64.Finish (tailOk)
open ProverAsm.Model.Shim (Consumes badInput allocFailed)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)

set_option Elab.async false

public section

/-! ## The name's `String` -/

/-- **`string_of`'s `String`**: capacity `c` and length `l` the bytes', the pointer `p` `1`
for none, else their new block, not null, handed out, live. -/
def StrNew (S : Nat) (σ0 σ1 : RtState) (m0 d : MachineData) (bs : List UInt8) (c p l : BitVec 64) :
    Prop :=
  c.toNat = bs.length ∧ l.toNat = bs.length ∧
    ((bs.length = 0 ∧ p = 1#64 ∧ σ1.live = σ0.live) ∨
      (bs.length ≠ 0 ∧ p ≠ 0 ∧ bs.length < 2 ^ 63 ∧
        Handed S σ0 σ1 (fun _ ↦ False) m0 d p bs.length ∧ BytesAt d.dmem p bs ∧
        σ1.live = (p, bs.length) :: σ0.live))

theorem StrNew.cap_lt {S : Nat} {σ0 σ1 : RtState} {m0 d : MachineData} {bs : List UInt8}
    {c p l : BitVec 64} (h : StrNew S σ0 σ1 m0 d bs c p l) : c.toNat < 2 ^ 63 := by
  obtain ⟨hc, -, h0 | h1⟩ := h
  · rw [hc, h0.1]; exact Nat.two_pow_pos _
  · rw [hc]; exact h1.2.2.1

/-- The name's `String` in memory that agrees with `d`. -/
theorem StrNew.congr {S : Nat} {σ0 σ1 : RtState} {m0 d d' : MachineData} {bs : List UInt8}
    {c p l : BitVec 64} (h : StrNew S σ0 σ1 m0 d bs c p l)
    (he : ∀ a, d'.dmem.get? a = d.dmem.get? a) : StrNew S σ0 σ1 m0 d' bs c p l := by
  obtain ⟨hc, hl, h0 | ⟨hn, hp, hlt, hH, hB, hlv⟩⟩ := h
  · exact ⟨hc, hl, .inl h0⟩
  · refine ⟨hc, hl, .inr ⟨hn, hp, hlt, ⟨fun i hi ↦ by rw [he]; exact hH.1 i hi, hH.2⟩, fun i hi ↦ ?_,
      hlv⟩⟩
    rw [he]; exact hB i hi

/-- **The name's `Vec<u8>`**: `(c, p, l)` holding the bytes. -/
theorem name_vec {S : Nat} {σ0 σ1 : RtState} {m0 d : MachineData} {s : String} {c p l : BitVec 64}
    (h : StrNew S σ0 σ1 m0 d s.toUTF8.toList c p l) :
    ProverX64V3Clmul.Shim.DecodeHint.VecF d.dmem 1 1 (fun e b ↦ d.dmem.get? e = some b) c.toNat p.toNat
      l.toNat s.toUTF8.toList := by
  have hlt := h.cap_lt
  obtain ⟨hc, hl, h0 | ⟨hn, hp, -, -, hB, -⟩⟩ := h
  · refine ⟨hl, Nat.le_of_eq hc.symm, hlt, by rw [h0.2.1]; decide, Nat.mod_one _, fun j hj ↦ ?_⟩
    rw [h0.1] at hj
    exact absurd hj (Nat.not_lt_zero _)
  · refine ⟨hl, Nat.le_of_eq hc.symm, hlt, fun h0 ↦ hp (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)),
      Nat.mod_one _,
      fun j hj ↦ ?_⟩
    have he : elemAddr p.toNat 1 j = p + BitVec.ofNat 64 j := by
      unfold elemAddr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.one_mul]
    rw [he]
    refine ⟨fun i hi ↦ ?_, hB j hj⟩
    rw [show i = 0 by omega, BitVec.add_zero, hB j hj]
    rfl

/-- **The name's block**: `vecBlock 1 c p`, live, handed out, at a pointer not null. -/
theorem name_blk {S : Nat} {σ0 σ1 : RtState} {m0 d : MachineData} {bs : List UInt8} {c p l : BitVec 64}
    (h : StrNew S σ0 σ1 m0 d bs c p l) :
    σ1.live = vecBlock 1 c.toNat p.toNat ++ σ0.live ∧ ∀ b ∈ vecBlock 1 c.toNat p.toNat,
      Handed S σ0 σ1 (fun _ ↦ False) m0 d b.1 b.2 ∧ b.1 ≠ 0 ∧ 0 < b.2 := by
  obtain ⟨hc, -, h0 | ⟨hn, hp, -, hH, -, hlv⟩⟩ := h
  · have : vecBlock 1 c.toNat p.toNat = [] := by unfold vecBlock; rw [hc, h0.1]; rfl
    rw [this]
    exact ⟨h0.2.2, fun b hb ↦ absurd hb (List.not_mem_nil)⟩
  · have : vecBlock 1 c.toNat p.toNat = [(p, bs.length)] := by
      unfold vecBlock
      rw [hc]
      simp only [hn, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.one_mul]
    rw [this]
    refine ⟨hlv, fun b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨hH, hp, Nat.pos_of_ne_zero hn⟩

/-- A name's bytes, the name `j` below the names' count. -/
theorem nameBytes_eq {names : List String} {j : Nat} (h : j < names.length) :
    nameBytes names j = names[j].toUTF8.toList := by
  unfold nameBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **`Print`'s hint** from the label's `String` `(c, p, l)` at the words `8`, `16`, `24`. -/
theorem print_hint {S : Nat} {σ0 σ1 : RtState} {m0 d : MachineData} {bs : List UInt8}
    {c p l : BitVec 64} {f : Flds} {x : Nat} (ht : f.tag = 15) (h4 : f.u4 = x) (h8 : f.w8 = c.toNat)
    (h16 : f.w16 = p.toNat) (h24 : f.w24 = l.toNat) (hn : StrNew S σ0 σ1 m0 d bs c p l) :
    HintAt f d.dmem (.print x) ∧ BlkOk S σ0 σ1 m0 d f := by
  have hlt := hn.cap_lt
  obtain ⟨hlive, hblk⟩ := name_blk hn
  have hb : blkOf f = vecBlock 1 c.toNat p.toNat := by
    simp only [blkOf, ht, h8, h16]
  rw [BlkOk, hb]
  refine ⟨⟨ht, h4, ?_, by rw [h8]; exact hlt, ?_, ?_⟩, hlive, hblk⟩
  all_goals obtain ⟨hc, hl, h0 | ⟨hn0, hp, -, -, hB, -⟩⟩ := hn
  · rw [h24, h8, hc, hl]
  · rw [h24, h8, hc, hl]
  · rw [h16, h0.2.1]; decide
  · rw [h16]; exact fun h ↦ hp (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · rw [h24, hl, h0.1]; exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  · rw [h16, h24, hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    intro i hi
    rw [hB i hi]
    rfl

/-- **A witness hint's name** from its `String` `(c, p, l)` at the words `16`, `24`, `32`. -/
theorem witness_vec {S : Nat} {σ0 σ1 : RtState} {m0 d : MachineData} {s : String}
    {c p l : BitVec 64} {f : Flds} (ht : f.tag = 6 ∨ f.tag = 7) (h16 : f.w16 = c.toNat)
    (h24 : f.w24 = p.toNat) (h32 : f.w32 = l.toNat) (hn : StrNew S σ0 σ1 m0 d s.toUTF8.toList c p l) :
    VecF d.dmem 1 1 (fun e b ↦ d.dmem.get? e = some b) f.w16 f.w24 f.w32 s.toUTF8.toList ∧
      BlkOk S σ0 σ1 m0 d f := by
  obtain ⟨hlive, hblk⟩ := name_blk hn
  have hb : blkOf f = vecBlock 1 c.toNat p.toNat := by
    rcases ht with h | h <;> simp only [blkOf, h, h16, h24]
  rw [BlkOk, hb, h16, h24, h32]
  exact ⟨name_vec hn, hlive, hblk⟩

/-- **A witness hint** from its name's `String` `(c, p, l)` at the words `16`, `24`, `32`, its other
words `hh`. -/
theorem witness_hint {S : Nat} {σ0 σ1 : RtState} {m0 d : MachineData} {s : String}
    {c p l : BitVec 64} {f : Flds} {h : ProverAsm.Model.Execute.RHint} (ht : f.tag = 6 ∨ f.tag = 7)
    (h16 : f.w16 = c.toNat) (h24 : f.w24 = p.toNat) (h32 : f.w32 = l.toNat)
    (hn : StrNew S σ0 σ1 m0 d s.toUTF8.toList c p l)
    (hh : VecF d.dmem 1 1 (fun e b ↦ d.dmem.get? e = some b) f.w16 f.w24 f.w32 s.toUTF8.toList →
      HintAt f d.dmem h) :
    HintAt f d.dmem h ∧ BlkOk S σ0 σ1 m0 d f :=
  have hw := witness_vec ht h16 h24 h32 hn
  ⟨hh hw.1, hw.2⟩

/-- **`StrOut` with the capacity not all ones** is the `String`. -/
theorem strOut_new {S : Nat} {σ0 σ1 : RtState} {m0 d : MachineData} {bs : List UInt8} {c p l : BitVec 64}
    (h : StrOut S σ0 σ1 m0 d bs c p l) (hc : c.toNat ≠ 2 ^ 64 - 1) : StrNew S σ0 σ1 m0 d bs c p l :=
  h.resolve_left fun h' ↦ hc h'.1

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
  {f : String → ProverAsm.Model.Shim.Dec (ProverAsm.Model.Execute.RHint × Nat × List Nat)} {c : Cut2}

/-! ## The leaves -/

/-- **`ALLOC_FAILED`**: the capacity all ones; the status `string_of` wrote, the return. -/
theorem str_failed (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c (StrP rt S σ0 m0 names) g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ [])
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut Sy (.var 16) [(1, 0, 8)] = true)
    (hL : (c.dirty ++ [(1, 0, 8)]).all (okq frameSize objs [1]) = true)
    (hL' : (c.dirty ++ [(1, 0, 8)]).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (h0 : ∀ j < 4, findWrite 1 (0 + j) Sy.mem = some (.lit 4294967295, 0 + j))
    (h4 : ∀ j < 4, findWrite 1 (4 + j) Sy.mem = some (.un (.bytes 0 4) .W64 (.var 43), 0 + j))
    (hc : (g 42).toNat = 2 ^ 64 - 1) (ha : NameArm (w m0) names arms f) :
    Done rt S σ0 names arms m0 st' := by
  obtain ⟨hdf, hj, σ1, hrt, hng, hout⟩ := hA.p
  have hA4 : (g 43).toNat % 2 ^ 32 = allocFailed ∧ σ1.live = σ0.live := by
    rcases hout with ⟨-, h4', hlv⟩ | hn
    · exact ⟨h4', hlv⟩
    · exact absurd (hc ▸ StrNew.cap_lt hn) (by decide)
  obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1]) (by decide) hA hreg hm hpc hok hL hL'
    hdf hrt
  exact ⟨h1, h2, hdf', σ1, post_of (fun _ h ↦ h.elim) hpost, hng, hrt'.2, [false], .error allocFailed,
    name_failed ha hj,
    status_u32 hm (by rw [hreg]; rfl) h0 h4 (by rw [eval_bytes04, Nat.mod_mod]; exact hA4.1), hA4.2⟩

/-- **A word not below `2^32`, no block**: the capacity `0`; `BAD_INPUT`, the return. -/
theorem str_bad_ret (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c (StrP rt S σ0 m0 names) g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ [])
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut Sy (.var 16) [(1, 0, 8)] = true)
    (hL : (c.dirty ++ [(1, 0, 8)]).all (okq frameSize objs [1]) = true)
    (hL' : (c.dirty ++ [(1, 0, 8)]).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (hbad : ∀ j < 8, findWrite 1 j Sy.mem = some (.lit 8589934591, j))
    (hc : (g 42).toNat = 0) (ha : NameArm (w m0) names arms f)
    (hf : ∀ hj : w m0 2 < names.length, f names[w m0 2] = ProverAsm.Model.Shim.fail badInput) :
    Done rt S σ0 names arms m0 st' := by
  obtain ⟨hdf, hj, σ1, hrt, hng, hout⟩ := hA.p
  have hn := strOut_new hout (by rw [hc]; decide)
  have hlv : σ1.live = σ0.live := by
    obtain ⟨hc', -, h0 | h1⟩ := hn
    · exact h0.2.2
    · exact absurd (hc'.symm.trans hc) h1.1
  obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1]) (by decide) hA hreg hm hpc hok hL hL'
    hdf hrt
  exact ⟨h1, h2, hdf', σ1, post_of (fun _ h ↦ h.elim) hpost, hng, hrt'.2, [true], .error badInput,
    name_word ha hj (hf hj), bad_out hm (by rw [hreg]; rfl) hbad, hlv⟩

/-- **A word not below `2^32`, the name's block**: the capacity not `0`; `BAD_INPUT`, the tail
call of `free` on the block. -/
theorem str_bad_free (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c (StrP rt S σ0 m0 names) g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ [])
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hok : tailOk frameSize c.toCut Sy lim = true)
    (hL : (c.dirty ++ lim).all (okq frameSize objs [1, 2]) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (hpc : st'.pc = Kraken.Labels.label! "free")
    (hrdi : Sy.reg .rdi = some (.var 43))
    (hbad : ∀ j < 8, findWrite 1 j Sy.mem = some (.lit 8589934591, j))
    (hc : (g 42).toNat ≠ 0) (hc' : (g 42).toNat ≠ 2 ^ 64 - 1) (ha : NameArm (w m0) names arms f)
    (hf : ∀ hj : w m0 2 < names.length, f names[w m0 2] = ProverAsm.Model.Shim.fail badInput) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st' := by
  obtain ⟨hdf, hj, σ1, hrt, hng, hout⟩ := hA.p
  obtain ⟨hc0, -, h0 | ⟨hn, hp, -, hH, -, hlv⟩⟩ := strOut_new hout hc'
  · exact absurd (hc0.trans h0.1) hc
  exact free_done hpre hS hfree hSf hA (fun _ h ↦ h.elim) hreg hm hok hL hL' hpc ((hm.df).trans hdf)
    hrt hng (hm.regs .rdi _ hrdi) hp hlv hH (bad_out hm (by rw [hreg]; rfl) hbad) (name_word ha hj (hf hj))

/-- **The hint at `chk`** with the name's block: `armPart` gives it on the answer `true`; its
words and block from the name's `String` (`hhb`). -/
theorem name_chk (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c (StrP rt S σ0 m0 names) g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ [])
    (hd : c.dirty = [(0, 0, frameSize)])
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + chk.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ c chk 8 Sy [] = true)
    (hcv : (c.dirty ++ []).all (covered σ [] c chk) = true)
    (hwl : writesWithin Sy [] = true) (hc' : (g 42).toNat ≠ 2 ^ 64 - 1)
    {h : ProverAsm.Model.Execute.RHint} {used : Nat} (ha : NameArm (w m0) names arms f)
    (hpart : ∀ hj : w m0 2 < names.length, f names[w m0 2] = pure (h, used, arms))
    (h26 : (gOf σ (c.envAt k g st.data) 28).toNat = 8 * (2 + used)) (hu : 2 + used < 11)
    (h27 : (gOf σ (c.envAt k g st.data) 29).toNat < 16)
    (h22 : (gOf σ (c.envAt k g st.data) 24).toNat < 2 ^ 32)
    (hhb : ∀ σ1, StrNew S σ0 σ1 m0 st'.data (nameBytes names (w m0 2)) (g 42) (g 43) (g 44) →
      HintAt (fldsOf (gOf σ (c.envAt k g st.data))) st'.data.dmem h ∧
        BlkOk S σ0 σ1 m0 st'.data (fldsOf (gOf σ (c.envAt k g st.data)))) :
    At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0)
      (gOf σ (c.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hdf, hj, σ1, hrt, hng, hout⟩ := hA.p
  have heq := same_nil hA hm hwl
  obtain ⟨hh, hblk⟩ := hhb σ1 ((strOut_new hout hc').congr heq)
  refine At2.next hA hm hpc hok (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    ?_ (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h.elim) ⟨(hm.df).trans hdf, σ1, [true], h, used, arms,
      2 + used, leaf_rt hpre hS hA hreg hm hwl (by decide) hrt, hng, name_ok ha hj (hpart hj), h26,
      le_refl _, hu, fun i h1 h2 ↦ absurd h2 (by omega), h27, h22, hh, hblk,
      armAt_entry hpre fun i hi ↦ by
        rw [heq, arm_kept hpre hS hA hreg hd (fun _ h ↦ h.elim) hi]⟩
  intro q hq
  simp only [chk, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (gOf σ (c.envAt k g st.data) 28).toNat < 81
    omega
  · exact h27
  · show ((Sym.un .trunc .W32 (.var 29)).eval (chk.envAt k _ st'.data)).toNat < 16
    rw [DecodeOp.toNat_trunc32]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h27

end

end

end ProverX64V3Clmul.Shim.DecodeHint
