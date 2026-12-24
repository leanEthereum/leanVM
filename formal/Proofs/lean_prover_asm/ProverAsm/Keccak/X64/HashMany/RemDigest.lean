module

public import ProverAsm.Keccak.X64.HashMany.RemTail
public meta import ProverAsm.Keccak.X64.HashMany.RemTail

/-!
# The remainder's input: its last permutation and its digest

After the padding (`pC`) the code XORs the frame's padded block into the lanes and calls `keccak_f`
on them (directive 1918). After it (1919) it stores the first four lanes at `out + 32 i` (1922) and
goes to the next input's head (`iC`) while one is left, else returns.

- `lastSt`: the input's state before its last permutation;
- `fP`, `FPP`: before the call; `dC`, `DCP`: after it; `oC`, `OCP`: at the digest's store, the
  input's 32 bytes of `out` a new region 11;
- `lastSt_hash`, `remOut_succ`: the digest is the scalar sponge's, `out` before input `i + 1`;
- `pf_spec`, `fd_spec`, `do_spec`, `oi_spec`: the steps, the last to `iC` or `Done`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Protocol.KeccakHash (rate padBlock padFirst littleEndianLane wordBytes)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **Before the input's last call of `keccak_f`** (1918). -/
def fP : Cut2 := pwCut 1918 1919 (tRegs ++ [(.rdi, .ptr 9 1472)]) tlW

/-- **After it** (1919). -/
def dC : Cut2 := pwCut 1919 0 tRegs tlW

/-- **At the digest's store** (1922): RAX the input's 32 bytes of `out` (region 11, ghost 74), YMM0
the first four lanes. -/
def oC : Cut2 :=
  { pwCut 1922 0 (tRegs ++ [(.rax, .ptr 11 0)]) tlW [(.mm0, [.var 100, .var 101, .var 102, .var 103])] with
    rs := pwRs ++ [(74, 32)] }

/-- The edge to the call: the padded block's words XORed into the rate's lanes. -/
def σpf : List (Nat × Sym) :=
  (List.range 17).map fun q => (100 + q, .bin .xor .W64 (.var (100 + q)) (.load 9 (1280 + 8 * q) 8))

/-- The edge to the store: the digest's place. -/
def σdo : List (Nat × Sym) := [(74, outS)]

/-- The edge to the next input: its index and its pointer plus 128. -/
def σoi : List (Nat × Sym) :=
  [(70, .bin .add .W64 (.var 70) (.lit 1)), (71, .bin .add .W64 (.var 71) (.var 3))]

/-- The input's state before its last permutation: the padded tail XORed into the rate. -/
def lastSt (m0 : MachineData) (i : Nat) : LeanVM.Semantics.KeccakState :=
  xorRate (remSt m0 i (lenN m0 / 136)) (finalBlock (tailB m0 i) padFirst)

section
variable [Kraken.Labels]

/-- **Before the call**: the lanes `lastSt`. -/
def FPP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, TFr m0 g d i ∧ ∀ q < 25, g (100 + q) = laneAt (lastSt m0 i) q

/-- **After the call**: the lanes permuted. -/
def DCP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, TFr m0 g d i ∧ ∀ q < 25, g (100 + q) = laneAt (LeanVM.Semantics.keccakF1600 (lastSt m0 i)) q

/-- **At the store**: the digest's place `out + 32 i`, the first four lanes permuted. -/
def OCP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, TFr m0 g d i ∧ g 74 = reg m0 .r8 + BitVec.ofNat 64 (32 * i) ∧
    ∀ q < 4, g (100 + q) = laneAt (LeanVM.Semantics.keccakF1600 (lastSt m0 i)) q

end

/-! ## The walks and their checks -/

set_option maxHeartbeats 0 in
sym_walk wPF := run code (jumpTable code) [1918] pC.i pC.S

set_option maxHeartbeats 0 in
sym_walk wFD := run code (jumpTable code) [] fP.i fP.S

set_option maxHeartbeats 0 in
sym_walk wDO := run code (jumpTable code) [1922] dC.i dC.S

set_option maxHeartbeats 0 in
sym_walk wOI := run code (jumpTable code) [1928] oC.i oC.S

theorem pf_ok : edgeOk2 σpf pC fP 11 wPF.S0 pwLim = true := by decide +kernel

theorem fd_ok : callOk2 [] [] resL fP dC 11 wFD.S0 [(10, 0, 8)] [(9, 1472, 1672)] [] = true := by
  decide +kernel

theorem fd_regs : wFD.S0.reg .rdi = some (.ptr 9 1472) ∧ wFD.S0.reg .rsp = some (.ptr 9 (-8)) := by
  decide +kernel

theorem do_ok : edgeOk2 σdo dC oC 11 wDO.S0 pwLim = true := by decide +kernel

theorem oi_ok : edgeOk2 σoi oC iC 10 wOI.S1 [(11, 0, 32)] = true := by decide +kernel

theorem oi_exit_ok : exitOk 48 oC.toCut wOI.S0 (.var 16) [(11, 0, 32)] = true := by decide +kernel

theorem oi_writes : writesWithin wOI.S0 [(11, 0, 32)] = true ∧ writesWithin wOI.S1 [(11, 0, 32)] = true := by
  decide +kernel

theorem oi_find : ∀ j < 4, ∀ t < 8, findWrite 11 (8 * j + t) wOI.S0.mem = some (.var (100 + j), t) ∧
    findWrite 11 (8 * j + t) wOI.S1.mem = some (.var (100 + j), t) := by decide +kernel

theorem sv_pf_ne : ∀ j < 125, (j < 100 ∨ 117 ≤ j) → sv σpf j = .var j := by decide +kernel

theorem sv_pf_lane : ∀ q < 17,
    sv σpf (100 + q) = .bin .xor .W64 (.var (100 + q)) (.load 9 (1280 + 8 * q) 8) := by decide +kernel

theorem sv_do_ne : ∀ j < 125, j ≠ 74 → sv σdo j = .var j := by decide +kernel

theorem sv_oi_ne : ∀ j < 125, j ≠ 70 → j ≠ 71 → sv σoi j = .var j := by decide +kernel

theorem sv_oi : sv σoi 70 = .bin .add .W64 (.var 70) (.lit 1) ∧
    sv σoi 71 = .bin .add .W64 (.var 71) (.var 3) := by decide +kernel

/-! ## The model -/

section
variable {S : Nat} {m0 : MachineData}

/-- Lane `q` before the last permutation: the padded block's word XORed into the rate. -/
theorem laneAt_lastSt (i : Nat) {q : Nat} (hq : q < 25) :
    laneAt (lastSt m0 i) q = if q < 17 then laneAt (remSt m0 i (lenN m0 / 136)) q ^^^
      (littleEndianLane (padBlock (tailB m0 i)) q).toBitVec
    else laneAt (remSt m0 i (lenN m0 / 136)) q := by
  unfold lastSt
  rw [laneAt_xorRate _ _ hq]
  split
  · rename_i h; rw [finalBlock_getElem _ h]
  · rfl

/-- **The input's digest** is the scalar sponge's. -/
theorem lastSt_hash {i : Nat} (hlen : (input (dataB m0) (lenN m0) i).length = lenN m0) :
    digestOf (LeanVM.Semantics.keccakF1600 (lastSt m0 i)) =
      hashFromState keccakF (input (dataB m0) (lenN m0) i) (stateK m0) := by
  rw [← stW_eq]
  unfold hashFromState absorb lastSt remSt tailB
  rw [hlen, keccakF_eq]
  show _ = digestOf (LeanVM.Semantics.keccakF1600 (xorRate (absorbBlocks LeanVM.Semantics.keccakF1600
    (input (dataB m0) (lenN m0) i) (lenN m0 / 136) (stW m0))
    (finalBlock (List.drop (lenN m0 / 136 * 136) (input (dataB m0) (lenN m0) i)) padFirst)))
  rw [show lenN m0 / 136 * 136 = blkN m0 from Nat.mul_comm _ _]

/-- **`out` before input `i + 1`**: before input `i`, then input `i`'s digest. -/
theorem remOut_succ {i : Nat} (hi0 : outLenN m0 / 128 * 4 ≤ i) :
    remOut m0 (i + 1) = remOut m0 i ++ hashFromState keccakF (input (dataB m0) (lenN m0) i) (stateK m0) := by
  unfold remOut
  rw [show i + 1 - outLenN m0 / 128 * 4 = i - outLenN m0 / 128 * 4 + 1 by omega, List.range'_concat,
    List.flatMap_append, List.flatMap_singleton, List.append_assoc,
    show outLenN m0 / 128 * 4 + 1 * (i - outLenN m0 / 128 * 4) = i by omega]

/-- A word's bytes, each `byteOf` of it. -/
theorem word_bytesAt {d : DataMem} {a : BitVec 64} {w : UInt64}
    (h : ∀ t < 8, d.get? (a + BitVec.ofNat 64 t) = some (byteOf w.toBitVec t)) :
    BytesAt d a (wordBytes w) := by
  rw [show wordBytes w = (List.range 8).map (byteOf w.toBitVec) by
    rw [← NativeRustcX64.Hasher.wordBytes_ofBitVec, UInt64.ofBitVec_toBitVec]]
  intro t ht
  rw [List.getElem_map, List.getElem_range]
  exact h t (by simpa using ht)

/-- **A digest's bytes**: the first four lanes' bytes. -/
theorem digest_bytesAt {d : DataMem} {a : BitVec 64} {s : LeanVM.Semantics.KeccakState}
    (h : ∀ j < 4, ∀ t < 8, d.get? (a + BitVec.ofNat 64 (8 * j + t)) = some (byteOf (laneAt s j) t)) :
    BytesAt d a (digestOf s) := by
  refine bytesAt_flatMap (c := 8) (fun _ => by simp [wordBytes]) _ _ fun j hj => ?_
  simp only [List.length_cons, List.length_nil] at hj
  refine word_bytesAt fun t ht => ?_
  rw [NativeRustcX64.Hasher.add_ofNat_add, h j (by omega) t ht]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp [laneAt]

end

/-! ## The steps -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The padded block's word `q`, as a cut of the frame reads it. -/
theorem pad_word {A : Cut2} (hArs : A.rs = pwRs) (h40 : g 40 = alignedBase m0)
    {tl : List UInt8}
    (hbuf : ∀ o < 136, st.data.dmem.get? (alignedBase m0 + BitVec.ofNat 64 (1280 + o)) = some ((padBlock tl).getD o 0))
    {q : Nat} (hq : q < 17) :
    (A.envAt k g st.data).load 9 (1280 + 8 * q) 8 = (littleEndianLane (padBlock tl) q).toBitVec := by
  obtain ⟨-, r9, -, -⟩ := pw_regions (c := A.toCut) hArs g
  have key : UInt64.ofBitVec ((A.envAt k g st.data).load 9 (1280 + 8 * q) 8) =
      littleEndianLane (padBlock tl) q := by
    unfold Env.load
    rw [laneOf_load, Env.base_eq (env := A.envAt k g st.data) r9, littleEndianLane_eq, h40]
    refine laneOf_congr fun t ht => ?_
    show (st.data.dmem.get? _).getD 0 = _
    rw [show 1280 + 8 * q + t = 1280 + (8 * q + t) by omega, hbuf _ (by omega)]
    rfl
  rw [← key]

/-- **To the last call**: the padded block XORed into the lanes. -/
theorem pf_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) pC (PCP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) fP (FPP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70) st := by
  obtain ⟨i, ⟨hdf, h40, h64, ⟨hi0, hi, h70, h71⟩, hout⟩, hl, hbuf⟩ := hA.p
  obtain ⟨-, r9, r10, -⟩ := pw_regions (c := pC.toCut) rfl g
  have r9' : (pC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  have r10' : (pC.envAt k g st.data).regions[10]? = some (alignedBase m0 - BitVec.ofNat 64 8, 8) := by
    rw [← h64]; exact r10
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) wPF (allOf_retOk (by decide +kernel)) ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hg : ∀ j < 125, (j < 100 ∨ 117 ≤ j) → gOf σpf (pC.envAt k g st.data) j = g j :=
    fun j hj h => by simp only [gOf, sv_pf_ne j hj h]; rfl
  have hso := hm.sameOutside_within hA.wf (writes_of_edge pf_ok)
  refine .done _ ⟨_, next_pw (B := fP) hA hm hpc pf_ok rfl rfl (fun q hq => hq) rfl rfl rfl rfl
    (fun j hj => sv_pf_ne j (by omega) (.inl (by omega))) (sv_pf_ne 64 (by decide) (.inl (by decide)))
    (by rw [h40, h64]) ?_, hn.of_match hA.wf rfl hm, hg 70 (by decide) (.inl (by decide))⟩
  refine ⟨i, ⟨hm.df.trans hdf, (hg 40 (by decide) (.inl (by decide))).trans h40,
    (hg 64 (by decide) (.inl (by decide))).trans h64,
    ⟨hi0, hi, (hg 70 (by decide) (.inl (by decide))).trans h70,
      (hg 71 (by decide) (.inl (by decide))).trans h71⟩,
    bytes_kept hso hout fun j hj => out_not_pw hpre r9' (.inr r10') (by
      rw [remOut_length m0 hi0] at hj; unfold outLenN at hi ⊢; omega)⟩, fun q hq => ?_⟩
  rw [laneAt_lastSt i hq]
  split
  · rename_i h17
    simp only [gOf, sv_pf_lane q h17]
    show BinOp.apply .xor .W64 (g (100 + q)) ((pC.envAt k g st.data).load 9 (1280 + 8 * q) 8) = _
    rw [pad_word (A := pC) rfl h40 hbuf h17, hl q hq]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rename_i h17
    rw [hg (100 + q) (by omega) (.inr (by omega))]
    exact hl q hq

/-- **The last call**: `keccak_f` on the lanes. -/
theorem fd_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) fP (FPP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) dC (DCP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70) st := by
  obtain ⟨i, ⟨hdf, h40, h64, ⟨hi0, hi, h70, h71⟩, hout⟩, hl⟩ := hA.p
  obtain ⟨-, r9, -, -⟩ := pw_regions (c := fP.toCut) rfl g
  have r9' : (fP.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) wFD (allOf_retIs (c := fP) (by decide +kernel)) ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  refine (kf_call (B := dC) (P' := fun g' d => DCP m0 g' d ∧ g' 70 = g 70) hR hpre hA rfl rfl
    rfl
    (fun q hq => hq) hdf h40 h64 rfl rfl rfl rfl rfl hm hpc fd_regs.1 fd_regs.2 fd_ok
    (lanes_bytes hA (fun w hw => List.mem_append_right _ hw) r9' hl)
    (fun d2 hdf2 hlanes hsame => ?_) hn).monoR fun _ ⟨g', h, hn'⟩ => ⟨g', h.of_and.1, hn', h.of_and.2⟩
  have hgk : ∀ j < 100, gC [] [] resL (fP.envAt k g st.data) d2 j = g j :=
    fun j hj => gC_other (.inl hj)
  refine ⟨⟨i, ⟨hdf2, (hgk 40 (by decide)).trans h40, (hgk 64 (by decide)).trans h64,
    ⟨hi0, hi, (hgk 70 (by decide)).trans h70, (hgk 71 (by decide)).trans h71⟩,
    bytes_kept hsame hout fun j hj h => ?_⟩, hlanes⟩, hgk 70 (by decide)⟩
  rw [remOut_length m0 hi0] at hj
  have := out_apart hpre (j := j) (by unfold outLenN at hi ⊢; omega)
  have hK : Keccak.keccakFStack ≤ max Keccak.keccakFStack S := Nat.le_max_left _ _
  have hK280 : Keccak.keccakFStack = 280 := rfl
  omega

/-- **To the digest's store**: the input's 32 bytes of `out` a new region. -/
theorem do_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) dC (DCP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) oC (OCP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70) st := by
  obtain ⟨i, ⟨hdf, h40, h64, ⟨hi0, hi, h70, h71⟩, hout⟩, hl⟩ := hA.p
  obtain ⟨-, r9, r10, -⟩ := pw_regions (c := dC.toCut) rfl g
  have r9' : (dC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  have r10' : (dC.envAt k g st.data).regions[10]? = some (alignedBase m0 - BitVec.ofNat 64 8, 8) := by
    rw [← h64]; exact r10
  have hfg := frame_ghosts hA (pw_rsE rfl) rfl
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) wDO (allOf_retOk (by decide +kernel)) ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hg : ∀ j < 125, j ≠ 74 → gOf σdo (dC.envAt k g st.data) j = g j :=
    fun j hj h => by simp only [gOf, sv_do_ne j hj h]; rfl
  have hso := hm.sameOutside_within hA.wf (writes_of_edge do_ok)
  have hk1 := hm.kept_ro hA.wf
  have hi32 : 32 * i + 32 ≤ outLenN m0 := by unfold outLenN at hi ⊢; omega
  have g74 : gOf σdo (dC.envAt k g st.data) 74 = reg m0 .r8 + BitVec.ofNat 64 (32 * i) := by
    show BinOp.apply .add .W64 (g 8) (BinOp.apply .shl .W64 (g 70) (BitVec.ofNat 64 5)) = _
    have hsh : BinOp.apply .shl .W64 (g 70) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * i) :=
      toNat_eq_ofNat (by rw [h70]; exact shl5_toNat (by have := (reg m0 .r9).isLt; unfold outLenN at hi32; omega))
    rw [hsh, show g 8 = reg m0 .r8 from hA.fixed.regs .r8]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hreg : ∀ r < 11, (oC.envAt k (gOf σdo (dC.envAt k g st.data)) st'.data).regions[r]? =
      (dC.envAt k g st.data).regions[r]? := by
    intro r hr
    show (oC.regions _)[r]? = (dC.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, show oC.rs = pwRs ++ [(74, 32)] from rfl,
      show dC.rs = pwRs from rfl, List.getElem?_append_left (by rw [pwRs_eq]; simp [rsE]; omega),
      pwRs_eq]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hg _ (by decide) (by decide)]
  have hbase : ∀ r < 11, (oC.envAt k (gOf σdo (dC.envAt k g st.data)) st'.data).base r =
      (dC.envAt k g st.data).base r := fun r hr => by unfold Env.base; rw [hreg r hr]
  refine .done _ ⟨_, hA.next (B := oC) (σ := σdo) hm hpc do_ok ?_ ?_ ?_ ?_ ?_, hn.of_match hA.wf rfl hm,
    gOf_var (sv_do_ne 70 (by decide) (by decide))⟩
  · exact fresh_out hpre (hA.kept.trans hk1) rfl rfl
      (by rw [hg 17 (by decide) (by decide)]; exact hA.fixed.base)
      ((hg 40 (by decide) (by decide)).trans h40) ((hg 64 (by decide) (by decide)).trans h64)
      (fun j hj => by
        rw [hg j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)]
        exact hfg j hj) (by decide) hi32 g74
  · intro q hq
    simp only [oC, pwCut, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [hbase 9 (by decide), hbase 10 (by decide), Env.base_eq r9', Env.base_eq r10',
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    have h0 := hA.m.bounds _ _ (show q ∈ dC.S.bounds from hq)
    simp only [oC, pwCut, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hbase 9 (by decide)]; exact h0
    · rw [hbase 3 (by decide)]; exact h0
    · rw [hbase 4 (by decide)]; exact h0
  · rintro a (h | h)
    · refine .inl (inLim_mono (fun q hq _ => ?_) h)
      simp only [show dC.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)] from rfl, pwLim,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp [oC, pwCut], hreg 0 (by decide)⟩
      · exact ⟨by simp [oC, pwCut], hreg 9 (by decide)⟩
      · exact ⟨by simp [oC, pwCut], hreg 10 (by decide)⟩
      · exact ⟨by simp [oC, pwCut], hreg 9 (by decide)⟩
      · exact ⟨by simp [oC, pwCut], hreg 10 (by decide)⟩
    · exact .inr h
  · refine ⟨i, ⟨hm.df.trans hdf, (hg 40 (by decide) (by decide)).trans h40,
      (hg 64 (by decide) (by decide)).trans h64,
      ⟨hi0, hi, (hg 70 (by decide) (by decide)).trans h70, (hg 71 (by decide) (by decide)).trans h71⟩,
      bytes_kept hso hout fun j hj => out_not_pw hpre r9' (.inr r10') (by
        rw [remOut_length m0 hi0] at hj; unfold outLenN at hi ⊢; omega)⟩, g74, fun q hq => ?_⟩
    rw [hg (100 + q) (by omega) (by omega)]
    exact hl q (by omega)

/-- **After the store**: the next input's head while one is left, else the return. -/
theorem oi_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) oC (OCP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' => Done S m0 st' ∨
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) iC (IP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70 + 1#64) st := by
  obtain ⟨i, ⟨hdf, h40, h64, ⟨hi0, hi, h70, h71⟩, hout⟩, h74, hl⟩ := hA.p
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, honw, -⟩, -⟩ := hpre'
  unfold NoWrap at honw
  have hi32 : 32 * i + 32 ≤ outLenN m0 := by unfold outLenN at hi ⊢; omega
  have hArs : ∀ r < 11, oC.rs[r]? = pwRs[r]? := fun r hr =>
    List.getElem?_append_left (by rw [pwRs_eq]; simp [rsE]; omega)
  have r9 : (oC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (oC.regions g)[9]? = _
    rw [Cut.regions_get, hArs 9 (by decide), pwRs_eq, ← h40]; rfl
  have r10 : (oC.envAt k g st.data).regions[10]? = some (alignedBase m0 - BitVec.ofNat 64 8, 8) := by
    show (oC.regions g)[10]? = _
    rw [Cut.regions_get, hArs 10 (by decide), pwRs_eq, ← h64]; rfl
  have r11 : (oC.envAt k g st.data).regions[11]? = some (reg m0 .r8 + BitVec.ofNat 64 (32 * i), 32) := by
    show (oC.regions g)[11]? = _
    rw [Cut.regions_get, ← h74]; rfl
  have eo : (reg m0 .r8 + BitVec.ofNat 64 (32 * i)).toNat = (reg m0 .r8).toNat + 32 * i := by
    unfold outLenN at hi32; rw [toNat_add_ofNat _ _ (by omega)]
  have hlim : ∀ a, InLim (oC.envAt k g st.data) [(11, 0, 32)] a →
      (reg m0 .r8).toNat + 32 * i ≤ a.toNat ∧ a.toNat < (reg m0 .r8).toNat + 32 * i + 32 := by
    rintro a ⟨q, hq, b, sz, hb, ha1, ha2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [r11] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at ha1 ha2
    rw [eo] at ha1 ha2
    omega
  have hlimH : ∀ a, InLim (oC.envAt k g st.data) [(11, 0, 32)] a → outH m0 g a := fun a h => by
    obtain ⟨h1, h2⟩ := hlim a h
    unfold outH InRange
    rw [toNat_sub_of_le _ _ (by omega)]
    omega
  -- `out` before input `i + 1`, at either leaf.
  have hdone : ∀ {S' : SState} {st' : MachineState}, Match (oC.envAt k g st.data) S' st'.data →
      writesWithin S' [(11, 0, 32)] = true →
      (∀ j < 4, ∀ t < 8, findWrite 11 (8 * j + t) S'.mem = some (.var (100 + j), t)) →
      BytesAt st'.data.dmem (reg m0 .r8) (remOut m0 (i + 1)) := by
    intro S' st' hm hww hf
    have hso := hm.sameOutside_within hA.wf hww
    rw [remOut_succ hi0, ← lastSt_hash (inputL_length hpre hi)]
    refine TreeFold.bytesAt_append (bytes_kept hso hout fun j hj h => ?_) ?_
    · rw [remOut_length m0 hi0] at hj
      have := (hlim _ h).1
      rw [toNat_add_ofNat _ _ (by unfold outLenN at hi32; omega)] at this
      omega
    · rw [remOut_length m0 hi0]
      refine digest_bytesAt fun j hj t ht => ?_
      rw [hm.mem 11 _ 32 r11 (8 * j + t) (by omega)]
      unfold memByte
      rw [hf j hj t ht]
      exact congrArg some (congrArg (byteOf · t) (hl j hj))
  have hwin := pw_window hpre hA hArs rfl h40 h64
  have hin : oC.In (hashManyRd S m0) (hashManyWr S m0) g :=
    in_slot hpre hA (X := [(74, 32)]) rfl rfl (by decide) h40 h64 fun j p hp => by
      match j, hp with
      | 0, hp => cases hp; exact ⟨32 * i, h74, by unfold outLenN at hi; omega⟩
      | _ + 1, hp => simp at hp
  refine At2.walkR hR.lift hp hA hin wOI (allOf_retOk (by decide +kernel)) ⟨?_, ?_, trivial⟩
  · -- The last input: the return.
    rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1))
        (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)))) = true := hc.1
    have hN : (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)).toNat = outLenN m0 / 32 := by
      rw [shr_toNat _ _ rfl, show g 9 = reg m0 .r9 from hA.fixed.regs .r9]; rfl
    have hI : (BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1)).toNat = i + 1 := by
      rw [h70]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := (reg m0 .r9).isLt; unfold outLenN at hi32; omega)]
    simp only [Bool.not_eq_true'] at h1
    rw [Bool.eq_false_iff, ne_eq, ult_iff, hI, hN] at h1
    have hlast : i + 1 = outLenN m0 / 32 := by omega
    refine .done _ (.inl (exit_post hpre hA hdf hm hpc oi_exit_ok (fun a h => ?_)
      (hn.of_match hA.wf rfl hm) ?_))
    · rcases inLim_append.mp h with h | h
      · exact .inl (hwin a h)
      · exact .inr (hlimH a h)
    · rw [← hlast]
      exact hdone hm oi_writes.1 fun j hj t ht => (oi_find j hj t ht).1
  · -- The next input.
    rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1))
        (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)))) = false := hc.1
    have hN : (BinOp.apply .shr .W64 (g 9) (BitVec.ofNat 64 5)).toNat = outLenN m0 / 32 := by
      rw [shr_toNat _ _ rfl, show g 9 = reg m0 .r9 from hA.fixed.regs .r9]; rfl
    have hI : (BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1)).toNat = i + 1 := by
      rw [h70]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := (reg m0 .r9).isLt; unfold outLenN at hi32; omega)]
    simp only [Bool.not_eq_false'] at h1
    rw [ult_iff, hI, hN] at h1
    have hg : ∀ j < 125, j ≠ 70 → j ≠ 71 → gOf σoi (oC.envAt k g st.data) j = g j :=
      fun j hj e1 e2 => by simp only [gOf, sv_oi_ne j hj e1 e2]; rfl
    refine .done _ (.inr ⟨_, pw_frame (B := iC) (σ := σoi) (P' := IP m0) hpre hA hm hpc oi_ok hlimH hArs
      rfl h64 (fun q hq => by simpa [oC, pwCut, Cut2.S, init] using hq)
      (fun j hj => sv_oi_ne j (by omega) (by omega) (by omega)) (fun _ _ => rfl) rfl rfl
      (fresh2_none (by decide)) (fun q hq => by cases hq) ?_, hn.of_match hA.wf rfl hm, by
        simp only [gOf, sv_oi.1]
        show BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1) = _
        simp only [BinOp.apply, low_W64, ext_W64]⟩)
    have h3 : (g 3).toNat = lenN m0 := by
      rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
    refine ⟨hm.df.trans hdf, (hg 40 (by decide) (by decide) (by decide)).trans h40, i + 1,
      ⟨by omega, h1, ?_, ?_⟩, hdone hm oi_writes.2 fun j hj t ht => (oi_find j hj t ht).2⟩
    · simp only [gOf, sv_oi.1]
      show BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1) = _
      rw [h70]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
    · simp only [gOf, sv_oi.2]
      show BinOp.apply .add .W64 (g 71) (g 3) = _
      rw [h71, show g 3 = BitVec.ofNat 64 (lenN m0) from toNat_eq_ofNat h3]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]
      congr 2
      omega

end

end

end ProverAsm.Keccak.X64.HashMany
