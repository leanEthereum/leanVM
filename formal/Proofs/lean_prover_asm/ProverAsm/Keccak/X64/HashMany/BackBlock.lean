module

public import ProverAsm.Keccak.X64.HashMany.FullBack
public meta import ProverAsm.Keccak.X64.HashMany.FullBack

/-!
# From after the 4-way Keccak-f back to the next whole block

The walk `wBack` from `backC` stores the lanes back into the states' array, moves the loop's
counters by 136 and the inputs' pointers to the next block, and leaves at the loop's head
(`blockC`, when another whole block is left) or after the loop (`.LBB203_34`).

- `σbb`: the next block's ghosts, the lanes from `Full.inLoc` (`laneSym`);
- `fresh_blocks`: block `b` of the four inputs as new regions 10 to 13 of `blockC`;
- `back_block`: the leaf at the loop's head is at `blockC` with `BlockP`, block `b + 1`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge
open LeanVM.Protocol.KeccakHash (rate)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- Lane `q % 4` of state `q / 4`'s lane at `Full.inLoc`, in `backC`'s atoms. -/
def laneSym (q : Nat) : Sym :=
  match (Full.inLoc[q / 4]?).getD (.slot 0) with
  | .reg r => .vreg r (q % 4)
  | .slot o => .load 9 (o + 8 * (q % 4)) 8

/-- `-136` as a 64-bit literal. -/
def m136 : Sym := .lit 18446744073709551480

/-- The next block's ghosts, from after the 4-way Keccak-f. -/
def σbb : List (Nat × Sym) :=
  [(50, .bin .add .W64 (.var 50) (.lit 1)), (51, .bin .add .W64 (.lit 136) (.var 51)),
    (52, .bin .add .W64 (.lit 136) (.var 52)), (53, .bin .add .W64 (.lit 136) (.var 53)),
    (54, .bin .add .W64 m136 (.var 54)), (55, .bin .add .W64 m136 (.var 55)),
    (56, .bin .add .W64 m136 (.var 56)), (57, .bin .add .W64 m136 (.var 57)),
    (58, .bin .add .W64 (.lit 136) (.var 58)),
    (60, .ptr 10 136), (61, .ptr 11 136), (62, .ptr 12 136), (63, .ptr 13 136)] ++
  (List.range 100).map fun q => (200 + q, laneSym q)

/-- The lanes at the tail's head from after the 4-way Keccak-f. -/
def σbt : List (Nat × Sym) := (List.range 100).map fun q => (200 + q, laneSym q)

end

set_option maxHeartbeats 0 in
sym_walk wBack := run code (jumpTable code) [378, 232] backC.i backC.S

theorem back_block_ok : edgeOk2 σbb backC blockC 10 wBack.S0 [(9, 0, 3136)] = true :=
  edgeOk2_of_edgeOkF (k0 := 50) (by decide +kernel)

public theorem back_tail_ok : edgeOk2 σbt backC tailC 10 wBack.S0 [(9, 0, 3136)] = true :=
  edgeOk2_of_edgeOkF (k0 := 200) (by decide +kernel)

public theorem back_writes : writesWithin wBack.S0 [(9, 0, 3136)] = true := by decide +kernel

theorem sv_bb_low : ∀ j < 50, sv σbb j = .var j := by decide +kernel

theorem sv_bb_state : ∀ i < 25, sv σbb (100 + i) = .var (100 + i) := by decide +kernel

theorem sv_bb_lane : ∀ q < 100, sv σbb (200 + q) = laneSym q := by decide +kernel

theorem sv_bb_cnt : sv σbb 50 = .bin .add .W64 (.var 50) (.lit 1) ∧
    sv σbb 51 = .bin .add .W64 (.lit 136) (.var 51) ∧ sv σbb 52 = .bin .add .W64 (.lit 136) (.var 52) ∧
    sv σbb 53 = .bin .add .W64 (.lit 136) (.var 53) ∧ sv σbb 54 = .bin .add .W64 m136 (.var 54) ∧
    sv σbb 55 = .bin .add .W64 m136 (.var 55) ∧ sv σbb 56 = .bin .add .W64 m136 (.var 56) ∧
    sv σbb 57 = .bin .add .W64 m136 (.var 57) ∧ sv σbb 58 = .bin .add .W64 (.lit 136) (.var 58) ∧
    ∀ i < 4, sv σbb (60 + i) = .ptr (10 + i) 136 := by
  decide +kernel

theorem laneSym_eq : ∀ i < 25, ∀ j < 4, laneSym (4 * i + j) = match Full.inLoc[i]? with
    | some (.reg r) => .vreg r j
    | some (.slot o) => .load 9 (o + 8 * j) 8
    | none => .lit 0 := by
  decide +kernel

public section

section
variable [Kraken.Labels]

/-- **A lane in `backC`'s atoms** is the machine's. -/
theorem laneSym_eval {E : Env} {d : MachineData} (hmem : E.mem0 = d.dmem)
    (hz : ∀ r, E.zmms r = d.zmms.get512 r) {i j : Nat} (hi : i < 25) (hj : j < 4) :
    (laneSym (4 * i + j)).eval E = laneIn d (E.base 9) j Full.inLoc[i] := by
  rw [laneSym_eq i hi j hj, show Full.inLoc[i]? = some Full.inLoc[i] from by simp [hi]]
  cases Full.inLoc[i] with
  | reg r => show lane64 (E.zmms r) j = _; rw [hz]; rfl
  | slot o =>
    show E.load 9 (o + 8 * j) 8 = ldOff d.dmem (E.base 9) (o + 8 * j) 8
    unfold Env.load ldOff
    rw [hmem]

end

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- `n` bytes of the inputs: data memory, not wrapping, apart from the stack. -/
theorem input_buf (hpre : HashManyPre S m0) {G : Nat} (hG : G < outLenN m0 / 128) {o n : Nat}
    (hn : 0 < n) (ho : o + n ≤ 4 * lenN m0 * G + 4 * lenN m0) :
    BufAt m0 (hashManyStack S) (reg m0 .rdi + BitVec.ofNat 64 o) n := by
  have ha := pre_arith hpre hG
  obtain ⟨-, -, -, -, -, -, ⟨hmap, hnw, hap⟩, -⟩ := hpre
  unfold NoWrap at hnw
  have hto : (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨fun i hi => ?_, by unfold NoWrap; rw [hto]; omega, by unfold Apart at hap ⊢; rw [hto]; omega⟩
  have := hmap (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **`n` bytes from offset `o` of each of group `G`'s four inputs** as new regions 10 to 13 of a
cut `B` over the frame's regions. -/
theorem fresh_inputs (hpre : HashManyPre S m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {B : Cut2} {n : Nat} (hn0 : 0 < n) (hrs : B.rs = frameC.rs ++ [(60, n), (61, n), (62, n), (63, n)])
    (hro : B.ro = frameC.ro ++ [10, 11, 12, 13]) (hborn : B.born = [])
    {g' : Nat → BitVec 64} (h17 : g' 17 + BitVec.ofNat 64 48 = rspOf m0)
    (h40 : g' 40 = alignedBase m0) {G o : Nat} (hG : G < outLenN m0 / 128)
    (ho : o + n ≤ lenN m0)
    (hbase : ∀ i < 4, g' (60 + i) = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + i * lenN m0 + o)) :
    Fresh2 m0 d (Out S m0) B g' 10 := by
  have hpre' := hpre
  obtain ⟨-, ⟨hnR, -, -⟩, -⟩ := hpre'
  obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
  have hn := hashManyStack_eq S
  have hK : 280 ≤ max keccakFStack S := Nat.le_max_left _ _
  have hbuf : ∀ i < 4, BufAt m0 (hashManyStack S) (g' (60 + i)) n := by
    intro i hi
    rw [hbase i hi]
    exact input_buf hpre hG hn0 (by
      have : i * lenN m0 ≤ 3 * lenN m0 := Nat.mul_le_mul_right _ (by omega)
      omega)
  have hrsE : B.rs = rsE ++ [(40, 3136), (60, n), (61, n), (62, n), (63, n)] := by
    rw [hrs, frameC_rs]; simp
  have hroE : ∀ r, r ∈ B.ro ↔ r ∈ [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] := by
    intro r; rw [hro]; simp [frameC, roE]
  have hwin : ∀ r2 b2 n2, r2 ∉ B.ro → (B.regions g')[r2]? = some (b2, n2) →
      (stackOf m0 (hashManyStack S)).toNat ≤ b2.toNat ∧
        b2.toNat + n2 ≤ (stackOf m0 (hashManyStack S)).toNat + (hashManyStack S + 8) := by
    intro r2 b2 n2 hr2 h2
    obtain ⟨q, hq, rfl, rfl⟩ := region_of h2
    have hs : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
        (rspOf m0).toNat - hashManyStack S := by bv_omega
    rw [hrsE] at hq
    unfold stackOf
    match r2, hq with
    | 0, hq =>
      simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      dsimp only
      have : (g' 17).toNat = (rspOf m0).toNat - 48 := by bv_omega
      omega
    | 9, hq =>
      simp [rsE] at hq
      subst hq
      dsimp only
      rw [h40]
      omega
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ =>
      exact absurd ((hroE _).mpr (by decide)) hr2
    | r + 14, hq => simp [rsE] at hq
  intro r hr b' sz hb'
  obtain ⟨q, hq, rfl, rfl⟩ := region_of hb'
  have key : ∀ i < 4, q = (60 + i, n) →
      Mapped d.dmem (g' q.1) q.2 ∧ NoWrap (g' q.1) q.2 ∧
      (∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) →
        (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart (g' q.1) q.2 b2 n2) ∧
      (r ∉ B.born → ∀ i < q.2, ¬Out S m0 (g' q.1 + BitVec.ofNat 64 i)) ∧
      (r ∈ B.born → ∀ i < q.2, Out S m0 (g' q.1 + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (g' q.1 + BitVec.ofNat 64 i) = none) := by
    intro i hi hqi
    subst hqi
    obtain ⟨hmap, hnw, hap⟩ := hbuf i hi
    have hrro : r ∈ B.ro := by
      rw [hrsE] at hq
      rw [hroE]
      match r, hq with
      | 10, _ | 11, _ | 12, _ | 13, _ => decide
      | 0, hq | 1, hq | 2, hq | 3, hq | 4, hq | 5, hq | 6, hq | 7, hq | 8, hq | 9, hq => omega
      | r + 14, hq => simp [rsE] at hq
    refine ⟨fun t ht => hk _ (hmap t ht), hnw, fun r2 b2 n2 _ h2 hor => ?_, fun _ t ht hO => ?_,
      fun hb => by rw [hborn] at hb; cases hb⟩
    · have hr2 : r2 ∉ B.ro := hor.resolve_left fun h => h hrro
      obtain ⟨w1, w2⟩ := hwin r2 b2 n2 hr2 h2
      exact apart_sub hap w1 w2
    · rw [out_iff hnR] at hO
      unfold NoWrap Apart stackOf at *
      have : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
          (rspOf m0).toNat - hashManyStack S := by bv_omega
      bv_omega
  rw [hrsE] at hq
  match r, hq with
  | 10, hq => exact key 0 (by decide) (by simpa [rsE] using hq.symm)
  | 11, hq => exact key 1 (by decide) (by simpa [rsE] using hq.symm)
  | 12, hq => exact key 2 (by decide) (by simpa [rsE] using hq.symm)
  | 13, hq => exact key 3 (by decide) (by simpa [rsE] using hq.symm)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => omega
  | r + 14, hq => simp [rsE] at hq

/-- **Block `b` of the four inputs** as `blockC`'s new regions 10 to 13. -/
theorem fresh_blocks (hpre : HashManyPre S m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {g' : Nat → BitVec 64} (h17 : g' 17 + BitVec.ofNat 64 48 = rspOf m0)
    (h40 : g' 40 = alignedBase m0) {G b : Nat} (hG : G < outLenN m0 / 128)
    (hb : 136 * (b + 1) ≤ lenN m0)
    (hbase : ∀ i < 4, g' (60 + i) = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + i * lenN m0 + 136 * b)) :
    Fresh2 m0 d (Out S m0) blockC g' 10 :=
  fresh_inputs hpre hk (n := 136) (by decide) rfl rfl rfl h17 h40 hG (by omega) hbase

/-- `len / 136`, as the head computes it. -/
theorem nblocks_eval (E : Env) :
    (BinOp.apply .shr .W64 (mhS.eval E) (BitVec.ofNat 64 7)).toNat = (E.vars 3).toNat / 136 := by
  have hm := mh_eval E
  have hx := (E.vars 3).isLt
  simp only [BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  rw [show (mhS.eval E).ushiftRight 7 = mhS.eval E >>> 7 from rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hm, magic_div _ hx]

omit [Host] in
theorem add_m136 {x : BitVec 64} {n : Nat} (hx : x = BitVec.ofNat 64 n) (hn : 136 ≤ n)
    (h64 : n < 2 ^ 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551480) x =
      BitVec.ofNat 64 (n - 136) := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem add_136 {x : BitVec 64} {n : Nat} (hx : x = BitVec.ofNat 64 n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 136) x = BitVec.ofNat 64 (n + 136) := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, ← BitVec.ofNat_add]

/-- **The leaf of `wBack` at the loop's head**: when another whole block is left, the machine is at
`blockC` with block `b + 1`. -/
theorem back_block (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) backC (BackP m0) g st)
    (hm : Match (backC.envAt k g st.data) wBack.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + blockC.i))
    (hc : (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1)) ≠
      BinOp.apply .shr .W64 (mhS.eval (backC.envAt k g st.data)) (BitVec.ofNat 64 7)) :
    At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) (gOf σbb (backC.envAt k g st.data)) st' := by
  obtain ⟨hdf, h40, hst, G, b, hG, hGA, hout, hb, hBA, hl⟩ := hA.p
  have hlow : ∀ j < 50, gOf σbb (backC.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, sv_bb_low j hj]; rfl
  have hreg9 : (backC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact block_region9
  have hso := hm.sameOutside_within hA.wf back_writes
  have ha := pre_arith hpre hG
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hL4 : 4 * lenN m0 < 2 ^ 64 := by have := (reg m0 .rsi).isLt; omega
  have h3 : (g 3).toNat = lenN m0 := by
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  obtain ⟨h50, h51, h52, h53, h54, h55, h56, h57, h58, h6x⟩ := hBA
  -- Another whole block is left.
  have hb2 : 136 * (b + 2) ≤ lenN m0 := by
    have hn := nblocks_eval (backC.envAt k g st.data)
    rw [show (backC.envAt k g st.data).vars 3 = g 3 from rfl, h3] at hn
    have : b + 1 ≠ lenN m0 / 136 := fun he => hc (BitVec.eq_of_toNat_eq (by
      rw [hn, ← he, h50]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega))
    omega
  obtain ⟨c50, c51, c52, c53, c54, c55, c56, c57, c58, c6x⟩ := sv_bb_cnt
  have hbase : ∀ i < 4, gOf σbb (backC.envAt k g st.data) (60 + i) =
      reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + i * lenN m0 + 136 * (b + 1)) := by
    intro i hi
    simp only [gOf, c6x i hi]
    show (backC.envAt k g st.data).base (10 + i) + BitVec.ofInt 64 136 = _
    rw [Env.base_eq (env := (backC.envAt k g st.data)) (block_region (g := g) hi), h6x i hi, BitVec.add_assoc]
    congr 1
    rw [show BitVec.ofInt 64 136 = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add]
    congr 1 <;> omega
  refine hA.next (B := blockC) hm hpc back_block_ok
    (fresh_blocks hpre hk (by rw [hlow 17 (by decide)]; exact hA.fixed.base)
      (by rw [hlow 40 (by decide)]; exact h40) hG (by omega) hbase)
    (fun q hq => by cases hq) ?_ ?_ ?_
  · intro q hq
    have hb : ∀ r < 10, (blockC.envAt k (gOf σbb (backC.envAt k g st.data)) st'.data).base r = (backC.envAt k g st.data).base r := by
      intro r hr
      show ((blockC.regions _)[r]?.map (·.1)).getD 0 = ((backC.regions g)[r]?.map (·.1)).getD 0
      rw [Cut.regions_get, Cut.regions_get]
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
        simp only [blockC, backC, blockRs, frameC_rs, rsE, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        exact hlow _ (by decide)
    simp only [blockC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    have key : ∀ r < 10, alignFact r 32 ∈ backC.S.bounds →
        ((alignFact r 32).1.eval (blockC.envAt k (gOf σbb (backC.envAt k g st.data)) st'.data)).toNat <
          (alignFact r 32).2 := by
      intro r hr hmem
      have h0 := hA.m.bounds _ _ hmem
      simp only [alignFact, Sym.eval] at h0 ⊢
      rw [hb r hr]
      exact h0
    rcases hq with rfl | rfl | rfl <;> exact key _ (by decide) (by simp [backC, frameC, Cut2.S, init])
  · have hr : ∀ r ∈ [0, 9], (blockC.envAt k (gOf σbb (backC.envAt k g st.data)) st'.data).regions[r]? = (backC.envAt k g st.data).regions[r]? := by
      intro r hr
      show (blockC.regions _)[r]? = (backC.regions g)[r]?
      rw [Cut.regions_get, Cut.regions_get]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [show blockC.rs[0]? = some (17, 56) from rfl, show backC.rs[0]? = some (17, 56) from rfl]
        simp only [Option.map_some]
        rw [hlow 17 (by decide)]
      · rw [show blockC.rs[9]? = some (40, 3136) from rfl,
          show backC.rs[9]? = some (40, 3136) from rfl]
        simp only [Option.map_some]
        rw [hlow 40 (by decide)]
    rintro a (⟨q, hq, b', sz, hb', h1, h2⟩ | h)
    · simp only [backC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl) | rfl
      · exact .inl ⟨(0, 0, 48), by simp [blockC], b', sz, by rw [hr 0 (by simp)]; exact hb', h1, h2⟩
      · exact .inl ⟨(9, 0, 3136), by simp [blockC], b', sz, by rw [hr 9 (by simp)]; exact hb', h1, h2⟩
      · exact .inl ⟨(9, 0, 3136), by simp [blockC], b', sz, by rw [hr 9 (by simp)]; exact hb', h1, h2⟩
    · exact .inr h
  · have hGA' : GroupAt m0 (gOf σbb (backC.envAt k g st.data)) G := by
      obtain ⟨h30, h33, h34, h35, h36, h37, h38, h39, h41, h31, h32'⟩ := hGA
      exact ⟨by rw [hlow 30 (by decide)]; exact h30, by rw [hlow 33 (by decide)]; exact h33,
        by rw [hlow 34 (by decide)]; exact h34, by rw [hlow 35 (by decide)]; exact h35,
        by rw [hlow 36 (by decide)]; exact h36, by rw [hlow 37 (by decide)]; exact h37,
        by rw [hlow 38 (by decide)]; exact h38, by rw [hlow 39 (by decide)]; exact h39,
        by rw [hlow 41 (by decide)]; exact h41, by rw [hlow 31 (by decide)]; exact h31,
        by rw [hlow 32 (by decide)]; exact h32'⟩
    have hBA' : BlockAt m0 (gOf σbb (backC.envAt k g st.data)) G (b + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbase⟩
      · simp only [gOf, c50]
        show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
        rw [h50]; simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
      · simp only [gOf, c51]; exact (add_136 h51).trans (by congr 1 <;> omega)
      · simp only [gOf, c52]; exact (add_136 h52).trans (by congr 1 <;> omega)
      · simp only [gOf, c53]; exact (add_136 h53).trans (by congr 1 <;> omega)
      · simp only [gOf, c54]; exact (add_m136 h54 (by omega) (by omega)).trans (by congr 1 <;> omega)
      · simp only [gOf, c55]; exact (add_m136 h55 (by omega) (by omega)).trans (by congr 1 <;> omega)
      · simp only [gOf, c56]; exact (add_m136 h56 (by omega) (by omega)).trans (by congr 1 <;> omega)
      · simp only [gOf, c57]; exact (add_m136 h57 (by omega) (by omega)).trans (by congr 1 <;> omega)
      · simp only [gOf, c58]; exact (add_136 h58).trans (by congr 1 <;> omega)
    have h9 : (backC.envAt k g st.data).base 9 = g 40 := Env.base_eq (env := (backC.envAt k g st.data)) (block_region9 (g := g))
    refine ⟨hm.df.trans hdf, by rw [hlow 40 (by decide)]; exact h40, fun i hi => ?_, G, b + 1, hG, hGA',
      bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
        rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega), by omega, hBA',
      fun i hi j hj => ?_⟩
    · simp only [gOf, sv_bb_state i hi]
      exact hst i hi
    · rw [show 200 + 4 * i + j = 200 + (4 * i + j) by omega]
      simp only [gOf, sv_bb_lane (4 * i + j) (by omega)]
      rw [laneSym_eval rfl (fun _ => rfl) hi hj, h9]
      exact hl ⟨i, hi⟩ j hj

end

end

end ProverAsm.Keccak.X64.HashMany
