module

public import ProverX64V3Clmul.Ntt.Transpose.CopyStream
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a block of the stream copy out

`c334_al`: the blocks' loop's aliases and its region `14`'s alignment, from `P334`. `block_pc`: a
leaf of the loop's walk copies block `q`'s 64 bytes from the buffer to the output, so the tile's
bytes up to the block's end are in the output.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The blocks' loop's aliases and bound** at a state of `P334`. -/
theorem c334_al (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : P334 x g d) :
    (∀ qa ∈ c334.aliases, qa.1.eval (c334.envAt k g d) =
      (c334.envAt k g d).base qa.2.1 + BitVec.ofInt 64 qa.2.2) ∧
    (∀ qb ∈ c334.bounds, (qb.1.eval (c334.envAt k g d)).toNat < qb.2) := by
  obtain ⟨-, -, -, e62, e63, e64, q, hq, h65, e67, e68, hPC⟩ := hP
  obtain ⟨⟨hHG, hVG, hlo, hhi, -, hmo, -⟩, -⟩ := id hPC
  obtain ⟨hB, -, hnw, hle, -, -, hsum, -, hal⟩ := hPC.counts hx
  let env := c334.envAt k g d
  have hb14 : env.regions[14]? = some (g 67, 64) := rfl
  have hb15 : env.regions[15]? = some (g 68, 64) := rfl
  have ho : ∀ a : BitVec 64, a + BitVec.ofNat 64 (fstOf x g + 64 * q) =
      a + BitVec.ofNat 64 (fstOf x g) + BitVec.ofNat 64 (64 * q) := fun a ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
  refine ⟨fun qa hqa ↦ ?_, fun qb hqb ↦ ?_⟩
  · have e : c334.aliases = aliasesV ++ [(.bin .add .W64 (.var 62) (.var 65), 14, 0),
        (.bin .add .W64 (.var 64) (.var 65), 14, 32), (.bin .add .W64 (.var 63) (.var 65), 15, 32)] := rfl
    rw [e, List.mem_append] at hqa
    rcases hqa with hqa | hqa
    · exact aliasesV_eval (c := c334) hx rfl hHG hVG hmo qa hqa
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
    rcases hqa with rfl | rfl | rfl
    · show g 62 + g 65 = env.base 14 + BitVec.ofInt 64 0
      rw [Env.base_eq hb14, e62, h65, e67, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ho,
        BitVec.add_assoc]
    · show g 64 + g 65 = env.base 14 + BitVec.ofInt 64 32
      rw [Env.base_eq hb14, e64, h65, e67, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, ho]
      ac_rfl
    · show g 63 + g 65 = env.base 15 + BitVec.ofInt 64 32
      rw [Env.base_eq hb15, e63, h65, e68, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, ho]
      ac_rfl
  · have e : c334.bounds = [alignFactAt 14 0 32] := rfl
    rw [e, List.mem_singleton] at hqb
    subst hqb
    show ((env.base 14 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 31).toNat < 1
    rw [Env.base_eq hb14, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      and31 (by
        have h0 := hal (by omega)
        rw [e67, hVG.2.2.2.2.2.2.2.2, toNat_add_ofNat _ _ (by omega)]
        omega)]
    decide

/-- **A block copied**: a leaf of the blocks' loop's walk, writing on the call's stack and block `q`
of region `14` from region `15`, leaves the tile's bytes up to the block's end in the output. -/
theorem block_pc (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) c334 (P334 x) g st (rtRel x.Rel)) {S : SState} {lim : List (Nat × Nat × Nat)}
    {d' : MachineData} (hm : Match (c334.envAt k g st.data) S d') (hwi : writesWithin S lim = true)
    (hlim : ∀ q ∈ lim, q = (0, 0, 8) ∨ q = (14, 0, 64))
    (hw : ∀ i < 64, findWrite 14 i S.mem = some (.load 15 (8 * (i / 8)) 8, i % 8)) :
    ∃ q, g 65 = BitVec.ofNat 64 (64 * q) ∧ 64 * q + 64 ≤ blocksOf x g ∧
      PC x g d' (fstOf x g + 64 * q + 64) := by
  obtain ⟨-, -, -, -, -, -, q, hq, h65, e67, e68, hPC⟩ := hA.p
  obtain ⟨⟨hHG, hVG, hlo, hhi, -⟩, l, len, hIn, hlen, e54, hfill, -⟩ := id hPC
  obtain ⟨_, _, hF, _, -⟩ := id hIn
  have hll : len ≤ l.2 := hF.2.2.2.1.2
  obtain ⟨hB, -, hnw, hle, -, -, hsum, -, -⟩ := hPC.counts hx
  have hrw : 0 < x.c.rowWords := by have := hx.2.2.2.2.2.2.1.1; omega
  let env := c334.envAt k g st.data
  have hb14 : env.regions[14]? = some (g 67, 64) := rfl
  have hb15 : env.regions[15]? = some (g 68, 64) := rfl
  have e44 : g 44 = x.c.outAddr (g 30).toNat 0 := hVG.2.2.2.2.2.2.2.2
  have hs := hm.sameOutside_within hA.wf hwi
  have hk := hm.kept_ro hA.wf
  refine ⟨q, h65, hq, hPC.transOut hx (by omega) hk hs (fun a ha ↦ ?_) (fun j h1 h2 ↦ ?_) hm.df⟩
  · obtain ⟨qq, hqq, b, sz, hb, h1, h2⟩ := ha
    rcases hlim qq hqq with rfl | rfl
    · exact .inl (hx.frameLim (c := c334) rfl (g17_eq hA) (by decide)
        ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩).1
    · rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 64) (by simpa using h1) h2
      refine .inr ⟨fstOf x g + 64 * q + i, by omega, by omega, ?_⟩
      rw [e67, e44, ProverAsm.Runtime.add_ofNat_add, Nat.add_assoc]
  · have hj : j - (fstOf x g + 64 * q) < 64 := by omega
    have hbw := hm.bytesAt_write hb14 (o := 8 * ((j - (fstOf x g + 64 * q)) / 8)) (n := 8)
      (v := .load 15 (8 * ((j - (fstOf x g + 64 * q)) / 8)) 8) (by omega) fun i hi ↦ by
        have := hw (8 * ((j - (fstOf x g + 64 * q)) / 8) + i) (by omega)
        rwa [show (8 * ((j - (fstOf x g + 64 * q)) / 8) + i) / 8 = (j - (fstOf x g + 64 * q)) / 8 by omega,
          show (8 * ((j - (fstOf x g + 64 * q)) / 8) + i) % 8 = i by omega] at this
    have hb := hbw ((j - (fstOf x g + 64 * q)) % 8) (by simp; omega)
    simp only [List.getElem_map, List.getElem_range] at hb
    have hl : (Sym.load 15 (8 * ((j - (fstOf x g + 64 * q)) / 8)) 8).eval env =
        BitVec.ofNat 64 (wordOf st.data.dmem (g 68 + BitVec.ofNat 64 (8 * ((j - (fstOf x g + 64 * q)) / 8))) 8) := by
      show env.load 15 _ 8 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb15]
      rfl
    have hsrc : g 68 + BitVec.ofNat 64 (8 * ((j - (fstOf x g + 64 * q)) / 8)) +
        BitVec.ofNat 64 ((j - (fstOf x g + 64 * q)) % 8) = g 54 + BitVec.ofNat 64 j := by
      rw [e68, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
      congr 2
      omega
    have hmap : Mapped st.data.dmem (g 68 + BitVec.ofNat 64 (8 * ((j - (fstOf x g + 64 * q)) / 8))) 8 :=
      fun i hi ↦ by
        rw [e68, e54, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
        exact hF.2.2.2.2.2.2.2.1 _ (by unfold lineBytes; omega)
    rw [hl, byteOf_ofNat (by omega), ← (show WordAt st.data.dmem _ 8 _ from ⟨hmap, rfl⟩).byte (by omega),
      hsrc, hfill.byte hrw (by omega)] at hb
    rw [← hb, e67, e44, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add,
      show fstOf x g + 64 * q + (8 * ((j - (fstOf x g + 64 * q)) / 8) + (j - (fstOf x g + 64 * q)) % 8) = j by
        omega]

end

end

end ProverX64V3Clmul.Ntt.Transpose
