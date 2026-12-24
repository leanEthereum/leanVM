module

public import ProverAsm.Keccak.X64.HashMany.PadWalk

/-!
# The padding: from its head to the last block's loop

At the padding's head (`padC`, `PadP`) lane `w` of each state has the tail's words and its partial
word XORed in. The walk (`pad_ok`) XORs in the padding lane and the end bit and reaches the last
block's loop (`tlC`) with `TlP`: lane `i` of state `j` at `inLoc` is lane `i` of `padSt`, the
scalar sponge's state before its last permutation (the tail's padded block XORed into the state
after the whole blocks), and `parReg` holds the column parities. The group's 128 bytes of `out`
are a new region there (`fresh_out`).

- `padSt_get`: `padSt`'s lanes from the tail's words, the padding lane and the end bit;
- `pad_exp`: the walk's lanes (`expT`) are `padSt`'s;
- `pad_step`: from `padC` to `tlC`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge
open LeanVM.Parameters LeanVM.Protocol.KeccakHash

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- State `j` of group `G` before its last permutation: the tail's padded block XORed into the state
after the whole blocks. -/
def padSt (m0 : MachineData) (G j : Nat) : LeanVM.Semantics.KeccakState :=
  xorRate (tailSt m0 G j) (finalBlock ((inputJ m0 G j).drop (blkN m0)) padFirst)

/-- **At the last block's loop**: group `G`'s states before the last permutation (`padSt`) at
`inLoc`, their column parities in `parReg`. -/
def TlP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧ g 64 = alignedBase m0 - BitVec.ofNat 64 8 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ BytesAt d.dmem (reg m0 .r8) (groupsOut m0 G) ∧
      (∀ (i : Fin 25), ∀ j < 4, laneIn d (g 40) j inLoc[i] = laneAt (padSt m0 G j) i) ∧
      ∀ (x : Fin 5), ∀ j < 4, lane64 (d.zmms.get512 parReg[x]) j =
        laneAt (padSt m0 G j) x ^^^ laneAt (padSt m0 G j) (x + 5) ^^^
          laneAt (padSt m0 G j) (x + 10) ^^^ laneAt (padSt m0 G j) (x + 15) ^^^
          laneAt (padSt m0 G j) (x + 20)

end

end

public section

section
variable [Kraken.Labels] {E : Env} {L : Nat} {m0 : MachineData}

omit [Kraken.Labels] in
theorem xor_shuffle (t f p e : UInt64) : t ^^^ (f ^^^ p ^^^ e) = e ^^^ (t ^^^ f ^^^ p) := by
  rw [← UInt64.xor_assoc, ← UInt64.xor_assoc, UInt64.xor_comm _ e]

omit [Kraken.Labels] in
/-- **Lane `i` of `padSt`**: the tail's words through the partial word's lane `w`, the padding lane
in lane `w`, the end bit in lane 16. -/
theorem padSt_get {G j : Nat} (hlen : (inputJ m0 G j).length = lenN m0) {i : Nat} (hi : i < 25) :
    (padSt m0 G j)[i] = (if i = 16 then endBit else 0) ^^^
      ((xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) (wordsN m0 + 1))[i] ^^^
        (if i = wordsN m0 then padFirstAt (partN m0) else 0)) := by
  have hdm := Nat.div_add_mod (lenN m0) 136
  have hdm8 := Nat.div_add_mod (lenN m0 % 136) 8
  have hml := Nat.mod_lt (lenN m0) (show 136 > 0 by decide)
  have hw : wordsN m0 < 17 := by unfold wordsN; omega
  have htl : ((inputJ m0 G j).drop (blkN m0)).length = lenN m0 % 136 := by
    rw [List.length_drop, hlen]; unfold blkN; omega
  have hword : ∀ i, (laneOf fun k => ((inputJ m0 G j).drop (blkN m0)).getD (8 * i + k) 0) =
      fromLeBytes (inputJ m0 G j) (blkN m0 + 8 * i) := fun i => by
    unfold fromLeBytes; exact laneOf_congr fun k _ => by rw [getD_drop, Nat.add_assoc]
  have hpast : ∀ i, wordsN m0 < i → fromLeBytes (inputJ m0 G j) (blkN m0 + 8 * i) = 0 := fun i h => by
    unfold fromLeBytes
    rw [laneOf_congr (g := fun _ => 0) fun k _ => getD_of_length_le _ (by
      rw [hlen]; unfold blkN wordsN at *; omega)]
    exact laneOf_zero
  simp only [padSt, xorRate, xorWords, Vector.getElem_ofFn]
  by_cases h17 : i < 17
  · simp only [h17, ↓reduceDIte]
    rw [finalBlock_getElem _ h17, lane_padBlock _ (by rw [htl]; exact hml) h17, htl, hword,
      show lenN m0 % 136 / 8 = wordsN m0 from rfl, show lenN m0 % 136 % 8 = partN m0 from rfl]
    by_cases hlt : i < wordsN m0 + 1
    · simp only [hlt, ↓reduceIte]
      exact xor_shuffle _ _ _ _
    · simp only [hlt, ↓reduceIte, hpast i (by omega), show ¬i = wordsN m0 by omega,
        UInt64.zero_xor, UInt64.xor_zero]
      exact UInt64.xor_comm _ _
  · simp only [h17, ↓reduceDIte, show ¬i < wordsN m0 + 1 by omega, show ¬i = wordsN m0 by omega,
      show ¬i = 16 by omega, ↓reduceIte, UInt64.zero_xor, UInt64.xor_zero]

/-- The padding lane: `PAD_FIRST` at the tail's first free byte. -/
theorem padS_eval (h3 : (E.vars 3).toNat = L) (h4 : 4 * L < 2 ^ 64) :
    padS.eval E = (padFirstAt (L % 136 % 8)).toBitVec := by
  have e9 := (pw_slots h3 h4).2.2.2.2.2.2.2.2
  have hq : L % 136 % 8 < 8 := Nat.mod_lt _ (by decide)
  have hpad : padS = .bin .shl .W64 (.lit 1) (.un .trunc .W32 (.bin .mul .W64 (slotV 1136) (.lit 8))) := by
    rw [slotV_pw.2.2.2.2.2.2.2.2]; rfl
  rw [hpad]
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32
    (BinOp.apply .mul .W64 ((slotV 1136).eval E) (BitVec.ofNat 64 8))) = _
  rw [e9]
  generalize L % 136 % 8 = q at hq ⊢
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

omit [Kraken.Labels] in
theorem endBit_toBitVec : endBit.toBitVec = BitVec.ofNat 64 9223372036854775808 := by decide

/-- **The walk's lanes at the loop are `padSt`'s**, word `w` the partial word's. -/
theorem pad_exp {G j i : Nat} (hlen : (inputJ m0 G j).length = lenN m0) (hi : i < 25)
    (h90 : E.vars (90 + j) =
      laneAt (xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) (wordsN m0 + 1)) (wordsN m0))
    (hl : ∀ i < 25, E.vars (200 + 4 * i + j) =
      laneAt (xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) (wordsN m0)) i)
    (hpad : padS.eval E = (padFirstAt (partN m0)).toBitVec) :
    (expT (wordsN m0) i j).eval E = laneAt (padSt m0 G j) i := by
  have hb : (if i = wordsN m0 then Sym.bin .xor .W64 (.var (90 + j)) padS
      else .var (200 + 4 * i + j)).eval E =
      (xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) (wordsN m0 + 1))[i].toBitVec ^^^
        (if i = wordsN m0 then padFirstAt (partN m0) else 0).toBitVec := by
    rw [← laneAt_lt hi]
    by_cases hw : i = wordsN m0
    · subst hw
      simp only [↓reduceIte]
      show BinOp.apply .xor .W64 (E.vars _) (padS.eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h90, hpad]
    · simp only [hw, ↓reduceIte]
      show E.vars _ = _
      rw [hl i hi, laneAt_xorWords_ne _ _ _ _ _ hw]
      exact BitVec.xor_zero.symm
  rw [laneAt_lt hi, padSt_get hlen hi]
  unfold expT
  by_cases h16 : i = 16
  · simp only [h16, ↓reduceIte] at hb ⊢
    show BinOp.apply .xor .W64 (BitVec.ofNat 64 9223372036854775808) _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hb, UInt64.toBitVec_xor, UInt64.toBitVec_xor, endBit_toBitVec]
  · simp only [h16, ↓reduceIte] at hb ⊢
    rw [hb, UInt64.toBitVec_xor, UInt64.toBitVec_xor]
    exact BitVec.zero_xor.symm

end

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- An input of the group has `len` bytes. -/
theorem inputJ_length (hpre : HashManyPre S m0) {G j : Nat} (hG : G < outLenN m0 / 128)
    (hj : j < 4) : (inputJ m0 G j).length = lenN m0 := by
  have ha := pre_arith hpre hG
  have hjL : j * lenN m0 ≤ 3 * lenN m0 := Nat.mul_le_mul_right _ (by omega)
  have e : (4 * G + j) * lenN m0 = 4 * lenN m0 * G + j * lenN m0 := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm G, ← Nat.mul_assoc]
  unfold inputJ input dataB
  simp only [List.length_take, List.length_drop, NativeRustcX64.bytesOf, List.length_map,
    List.length_range, e]
  omega

/-- The entry's regions but the frame are apart from `out`. -/
theorem entry_out_apart (hpre : HashManyPre S m0) {r : Nat} {b : BitVec 64} {sz : Nat} (hr : r ≠ 0)
    (h : (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz)) :
    Apart (reg m0 .r8) (reg m0 .r9).toNat b sz := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hos, hat, hgot⟩ := hpre
  obtain ⟨q, hq, rfl, rfl⟩ := region_of h
  rw [entryC_rs] at hq
  have tab : ∀ (l : Label) (bs : List UInt8), (l, bs) ∈ hashManyTables →
      Apart (reg m0 .r8) (reg m0 .r9).toNat (Kraken.Labels.label! l).toBitVec bs.length :=
    fun l bs hm => hat _ hm
  match r, hq with
  | 1, hq =>
    cases hq
    show Apart _ _ (entryG m0 48 labsE 2) 200
    rw [entryG_low (by decide)]
    exact hos
  | 2, hq =>
    cases hq
    rw [show (18 : Nat) = 18 + 0 from rfl, entryG_lab (by decide)]
    have := tab rcLabel rcBytes (by simp [hashManyTables])
    rwa [len_rc] at this
  | 3, hq =>
    cases hq
    rw [show (19 : Nat) = 18 + 1 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_0" rot8Shuffle (by simp [hashManyTables])
    rwa [len_rot8] at this
  | 4, hq =>
    cases hq
    rw [show (20 : Nat) = 18 + 2 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_1" rot56Shuffle (by simp [hashManyTables])
    rwa [len_rot56] at this
  | 5, hq =>
    cases hq
    rw [show (21 : Nat) = 18 + 3 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_2" (wordsBytes [0x8000000000000000]) (by simp [hashManyTables])
    rwa [len_w1] at this
  | 6, hq =>
    cases hq
    rw [show (22 : Nat) = 18 + 4 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_3" (wordsBytes [keccakRC.getD 22 0]) (by simp [hashManyTables])
    rwa [len_w1] at this
  | 7, hq =>
    cases hq
    rw [show (23 : Nat) = 18 + 5 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_4" (wordsBytes [keccakRC.getD 23 0]) (by simp [hashManyTables])
    rwa [len_w1] at this
  | 8, hq =>
    cases hq
    rw [show (24 : Nat) = 18 + 6 from rfl, entryG_lab (by decide)]
    obtain ⟨-, -, -, ha⟩ := hgot.1 "memcpy" (by simp)
    have := ha _ (List.mem_singleton_self _)
    show Apart _ _ (gotAddr "memcpy") 8
    unfold Apart at this ⊢
    dsimp only at this
    omega
  | r + 9, hq => simp [rsE] at hq

/-- A cut's region `1` to `8` over the entry's ghosts is the entry's. -/
theorem entry_region {c : Cut} {g' : Nat → BitVec 64} (hrs : ∀ r < 9, c.rs[r]? = rsE[r]?)
    (hg : ∀ j ∈ [2, 18, 19, 20, 21, 22, 23, 24], g' j = entryG m0 48 labsE j)
    {r : Nat} (hr0 : r ≠ 0) (hr9 : r < 9) {b : BitVec 64} {sz : Nat}
    (h : (c.regions g')[r]? = some (b, sz)) :
    (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz) := by
  obtain ⟨q, hq, rfl, rfl⟩ := region_of h
  rw [hrs r hr9] at hq
  rw [Cut.regions_get, entryC_rs, hq]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  match r, hq with
  | 1, hq => cases hq; exact (hg 2 (by simp)).symm
  | 2, hq => cases hq; exact (hg 18 (by simp)).symm
  | 3, hq => cases hq; exact (hg 19 (by simp)).symm
  | 4, hq => cases hq; exact (hg 20 (by simp)).symm
  | 5, hq => cases hq; exact (hg 21 (by simp)).symm
  | 6, hq => cases hq; exact (hg 22 (by simp)).symm
  | 7, hq => cases hq; exact (hg 23 (by simp)).symm
  | 8, hq => cases hq; exact (hg 24 (by simp)).symm
  | 0, _ => exact absurd rfl hr0
  | r + 9, _ => exact absurd hr9 (by omega)

/-- **`n` bytes of `out` from `o`** (ghost `v`), a new region 11 at a cut of the frame and the
return address's slot: the group's 128 bytes at the last block's loop, an input's digest. -/
theorem fresh_out (hpre : HashManyPre S m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {B : Cut2} {v len : Nat} (hrs : B.rs = pwRs ++ [(v, len)]) (hborn : B.born = [10]) {g' : Nat → BitVec 64}
    (h17 : g' 17 + BitVec.ofNat 64 48 = rspOf m0) (h40 : g' 40 = alignedBase m0)
    (h64 : g' 64 = alignedBase m0 - BitVec.ofNat 64 8)
    (hfg : ∀ j ∈ [2, 18, 19, 20, 21, 22, 23, 24], g' j = entryG m0 48 labsE j) {o : Nat}
    (hl0 : 0 < len) (hO : o + len ≤ outLenN m0) (hv : g' v = reg m0 .r8 + BitVec.ofNat 64 o) :
    Fresh2 m0 d (Out S m0) B g' 11 := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hn := hashManyStack_eq S
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hom, honw, hoap⟩, -⟩ := hpre'
  unfold Apart stackOf at hoap
  rw [hRn] at hoap
  unfold NoWrap at honw
  unfold outLenN at hO
  have eo : (reg m0 .r8 + BitVec.ofNat 64 o).toNat = (reg m0 .r8).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrs' : B.rs = rsE ++ [(40, 3136), (64, 8), (v, len)] := by
    rw [hrs, pwRs_eq]; simp
  intro r hr b n hb
  have hr11 : r = 11 := by
    refine Nat.le_antisymm ?_ hr
    refine Nat.le_of_not_lt fun h => ?_
    rw [Cut.regions_get, hrs', List.getElem?_eq_none (by simp [rsE]; omega)] at hb
    cases hb
  subst hr11
  rw [Cut.regions_get, hrs'] at hb
  simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [hv]
  refine ⟨fun i hi => hk _ ?_, by unfold NoWrap; rw [eo]; omega, fun r2 b2 n2 hne h2 _ => ?_,
    fun _ i hi h => ?_, fun h => absurd (hborn ▸ h) (by decide)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hom _ (by omega)
  · obtain ⟨q, hq, rfl, rfl⟩ := region_of h2
    rw [hrs'] at hq
    unfold Apart
    rw [eo]
    match r2, hq with
    | 0, hq =>
      simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      have h17' := congrArg BitVec.toNat h17
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h17'
      have := (g' 17).isLt
      dsimp only
      omega
    | 9, hq =>
      simp [rsE] at hq
      subst hq
      dsimp only
      rw [h40]
      omega
    | 10, hq =>
      simp [rsE] at hq
      subst hq
      dsimp only
      rw [h64, e8]
      omega
    | 11, _ => exact absurd rfl hne
    | 1, hq | 2, hq | 3, hq | 4, hq | 5, hq | 6, hq | 7, hq | 8, hq =>
      have hap := entry_out_apart hpre (by decide) (entry_region (c := B.toCut) (fun r hr => by
        rw [hrs', List.getElem?_append_left (by simp [rsE]; omega)]) hfg (by decide) (by decide) h2)
      unfold Apart at hap
      omega
    | r + 12, hq => simp [rsE] at hq
  · rw [out_iff hnR, toNat_add_ofNat _ _ (by omega), eo] at h
    omega

/-- **From the padding's head to the last block's loop.** -/
theorem pad_step {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) padC (PadP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) tlC (TlP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30) st := by
  obtain ⟨G, hb, h90⟩ := hA.p
  have hb' := hb
  obtain ⟨hdf, h40, h64, hst, ⟨hG, hGA, hout, h78, hlanes⟩, h88⟩ := hb'
  have hw : wordsN m0 < 17 := by unfold wordsN; omega
  obtain ⟨h4, -⟩ := len_facts hpre hG
  have hB : At2 k m0 48 (Out S m0) (outH m0) (padW (wordsN m0)) (PadP m0) g st := by
    refine At2.retarget hA rfl fun q hq => ?_
    simp only [padW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA.m.regs _ _ rfl
    · exact hA.m.regs _ _ rfl
    · exact hA.m.regs _ _ rfl
    · exact hA.m.regs _ _ rfl
    · exact hA.m.regs _ _ rfl
    · exact (hA.m.regs .r13 (.var 88) rfl).trans h88
    · exact hA.m.regs _ _ rfl
  have hfg := frame_ghosts hB (pw_rsE rfl) rfl
  obtain ⟨l, hl', hok⟩ := pad_ok _ hw
  simp only [padOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hall, he⟩, hlc⟩, hpc'⟩ := hok
  have he2 := edgeOk2_of_edgeOkF he
  have hstop : ∀ lf ∈ l, lf.stop = .at 1072 ∧ lf.S = leafSt l (.at 1072) := fun lf hlf => by
    have := List.all_eq_true.mp hall lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this
  refine At2.walkR hR.lift hp hB (in_slot hpre hB (X := []) rfl rfl (fun _ hr => hr) h40 h64
    fun _ _ h => by simp at h) hl' (allOf_retOk (List.all_eq_true.mpr fun lf hlf => by
    rw [(hstop lf hlf).1]; rfl)) (allOf_of_forall fun lf hlf st' hh => ?_)
  obtain ⟨hm, -, hpc⟩ := hh
  rw [(hstop lf hlf).2] at hm
  rw [(hstop lf hlf).1] at hpc
  have hk1 := hm.kept_ro hB.wf
  have h3 : (((padW (wordsN m0)).envAt k g st.data).vars 3).toNat = lenN m0 := by
    show (g 3).toNat = _
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hpad := padS_eval h3 h4
  obtain ⟨-, r9, r10, -⟩ := pw_regions (c := (padW (wordsN m0)).toCut) rfl g
  have hreg : ∀ r < 11, (tlC.envAt k (gOf [] ((padW (wordsN m0)).envAt k g st.data)) st'.data).regions[r]? =
      ((padW (wordsN m0)).envAt k g st.data).regions[r]? := by
    intro r hr
    show (tlC.regions _)[r]? = ((padW (wordsN m0)).regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, show tlC.rs = pwRs ++ [(33, 128)] from rfl,
      show (padW (wordsN m0)).rs = pwRs from rfl, List.getElem?_append_left (by
        rw [pwRs_eq]; simp [rsE]; omega)]
    rfl
  have hbase : ∀ r < 11, (tlC.envAt k (gOf [] ((padW (wordsN m0)).envAt k g st.data)) st'.data).base r =
      ((padW (wordsN m0)).envAt k g st.data).base r := fun r hr => by unfold Env.base; rw [hreg r hr]
  refine .done _ ⟨_, hB.next (B := tlC) (σ := []) hm hpc he2 ?_ ?_ ?_ ?_ ?_,
    hn.of_match hB.wf rfl hm, rfl⟩
  · exact fresh_out hpre (hB.kept.trans hk1) rfl rfl hB.fixed.base h40 h64 hfg
      (o := 128 * G) (by decide) (by unfold outLenN at hG ⊢; omega) hGA.2.1
  · intro q hq
    simp only [tlC, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [hbase 9 (by decide), hbase 10 (by decide), Env.base_eq r9, Env.base_eq r10, h64, h40,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    have h0 := hB.m.bounds _ _ (show q ∈ (padW (wordsN m0)).S.bounds from hq)
    simp only [tlC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hbase 9 (by decide)]; exact h0
    · rw [hbase 3 (by decide)]; exact h0
    · rw [hbase 4 (by decide)]; exact h0
  · rintro a (h | h)
    · refine .inl (inLim_mono (fun q hq _ => ?_) h)
      simp only [show (padW (wordsN m0)).dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)] from rfl,
        pwLim, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp [tlC], hreg 0 (by decide)⟩
      · exact ⟨by simp [tlC], hreg 9 (by decide)⟩
      · exact ⟨by simp [tlC], hreg 10 (by decide)⟩
      · exact ⟨by simp [tlC], hreg 9 (by decide)⟩
      · exact ⟨by simp [tlC], hreg 10 (by decide)⟩
    · exact .inr h
  · have hexp : ∀ i < 25, ∀ j < 4, (expT (wordsN m0) i j).eval ((padW (wordsN m0)).envAt k g st.data) =
        laneAt (padSt m0 G j) i := fun i hi j hj =>
      pad_exp (inputJ_length hpre hG hj) hi (h90 j hj) (fun i hi => hlanes i hi j hj) hpad
    refine ⟨hm.df.trans hdf, h40, h64, hst, G, hG, hGA, out_kept hpre hB rfl h40 h64 hG hm
      (writes_of_edge he2) hout, fun i j hj => ?_, fun x j hj => ?_⟩
    · show laneIn st'.data (g 40) j _ = _
      rw [lanesChk_spec hm hB.wf (show ((padW (wordsN m0)).envAt k g st.data).regions[9]? =
        some (g 40, 3136) from r9) hlc i hj, hexp i i.isLt j hj]
    · rw [parChk_spec hm hpc' x hj, hexp _ (by omega) j hj, hexp _ (by omega) j hj,
        hexp _ (by omega) j hj, hexp _ (by omega) j hj, hexp _ (by omega) j hj]

end

end

end ProverAsm.Keccak.X64.HashMany
