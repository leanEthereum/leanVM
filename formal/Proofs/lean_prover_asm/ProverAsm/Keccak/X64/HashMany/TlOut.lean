module

public import ProverAsm.Keccak.X64.HashMany.GroupOut
public import Elf.X64.Sym.LoadBytes
public import NativeRustcX64.TreeFold.Bytes

/-!
# A group's digests in `out`

After the last block's 4-way Keccak-f (`tl_loop`) the group's 128 bytes of `out` hold its four
digests, and the bytes before them are those of the groups before it: `out` holds the digests of
`G + 1` groups (`tl_out`).

- `bytesAt_flatMap`: pieces of one length, each at its place, are their concatenation;
- `post_cases`, `loop_cases`: what the loop and the block after it write, in `tlC`'s regions;
- `out_before`: the groups before `G` are outside what the loop and the block after it write.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Fast.Keccak

public section

/-- **Pieces of `c` bytes**, piece `j` at `a + c·j`, are their concatenation at `a`. -/
theorem bytesAt_flatMap {α : Type} {d : DataMem} {c : Nat} {f : α → List UInt8}
    (hl : ∀ x, (f x).length = c) :
    ∀ (L : List α) (a : BitVec 64),
      (∀ j (hj : j < L.length), BytesAt d (a + BitVec.ofNat 64 (c * j)) (f L[j])) →
        BytesAt d a (L.flatMap f)
  | [], _, _ => fun i hi => by simp at hi
  | x :: L, a, h => by
    have h0 := h 0 (by simp)
    rw [Nat.mul_zero, List.getElem_cons_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] at h0
    rw [List.flatMap_cons]
    refine TreeFold.bytesAt_append h0 ?_
    rw [hl x]
    refine bytesAt_flatMap hl L _ fun j hj => ?_
    have := h (j + 1) (by simp; omega)
    rwa [List.getElem_cons_succ, show c * (j + 1) = c + c * j by rw [Nat.mul_succ, Nat.add_comm],
      ← Hasher.add_ofNat_add] at this

theorem length_digestOf (s : KeccakState) : (digestOf s).length = 32 := by
  simp [digestOf, wordBytes]

/-- The ranges the loop and the block after it write: in the frame (region `0`) or the group's
128 bytes of `out` (region `6`). -/
theorem postLim_cases : ∀ q ∈ postLim, (q.1 = 0 ∧ q.2.2 ≤ 3136) ∨ q = (6, 0, 128) := by decide

/-- The ranges the loop writes: in the frame (region `0`). -/
theorem loopLim_cases : ∀ q ∈ loopLim, q.1 = 0 ∧ q.2.2 ≤ 3136 := by decide

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **What the loop and the block after it write**, over `tlC`'s environment renamed: a range
of the frame (ghost 40) or the group's 128 bytes of `out` (ghost 33). -/
theorem post_cases {a : BitVec 64}
    (h : InLim (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) postLim a) :
    (∃ q ∈ postLim, q.1 = 0 ∧ q.2.2 ≤ 3136 ∧ (g 40).toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < (g 40).toNat + q.2.2) ∨
      ((g 33).toNat ≤ a.toNat ∧ a.toNat < (g 33).toNat + 128) := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨r, hr, hb⟩ := regions_renEnv hb
  rcases postLim_cases q hq with ⟨h0, hsz⟩ | rfl
  · rw [h0] at hr
    cases hr
    obtain hb | ⟨hb, -⟩ := hb
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨q, hq, h0, hsz, h1, h2⟩
    · cases hb
  · cases hr
    obtain hb | ⟨hb, -⟩ := hb
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr ⟨by simpa using h1, h2⟩
    · cases hb

/-- **What the loop writes**, over `tlC`'s environment renamed: a range of the frame. -/
theorem loop_cases {a : BitVec 64}
    (h : InLim (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) loopLim a) :
    ∃ q ∈ loopLim, q.2.2 ≤ 3136 ∧ (g 40).toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < (g 40).toNat + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨r, hr, hb⟩ := regions_renEnv hb
  obtain ⟨h0, hsz⟩ := loopLim_cases q hq
  rw [h0] at hr
  cases hr
  obtain hb | ⟨hb, -⟩ := hb
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨q, hq, hsz, h1, h2⟩
  · cases hb

/-- **The groups before `G`** are outside what the loop and the block after it write. -/
theorem out_before (hpre : HashManyPre S m0) {G : Nat} (hG : G < outLenN m0 / 128)
    (h40 : g 40 = alignedBase m0) (h33 : g 33 = reg m0 .r8 + BitVec.ofNat 64 (128 * G))
    {i : Nat} (hi : i < 128 * G) :
    ¬InLim (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) postLim
      (reg m0 .r8 + BitVec.ofNat 64 i) := fun h => by
  have h9 : (tlC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; rfl
  rcases post_cases h with ⟨q, -, -, hsz, h1, h2⟩ | ⟨h1, -⟩
  · rw [h40] at h1 h2
    exact frame_not_out hpre h9 (i := i) (by unfold outLenN at hG ⊢; omega)
      ⟨(9, 0, 3136), List.mem_singleton_self _, alignedBase m0, 3136, h9, by dsimp only; omega,
        by dsimp only; omega⟩
  · obtain ⟨-, -, -, -, -, -, -, -, ⟨-, honw, -⟩, -⟩ := hpre
    unfold NoWrap at honw
    unfold outLenN at hG
    rw [h33, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h1
    omega

/-- **The digests of `G + 1` groups in `out`**: from `tlC`, the loop and the block after it. -/
theorem tl_out {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) tlC (TlP m0) g st) :
    ∃ G, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ Eventually tr (fun st' =>
      let E := renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions
      ∃ d : MachineData, (envOf E d).WFRo ∧ Match (envOf E d) outC st'.data ∧
      PcOk (envOf E d) exitC (Host.addrOf (k + postOff + postBlk.length)) st' ∧
      BytesAt st'.data.dmem (reg m0 .r8) (groupsOut m0 (G + 1)) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InLim E postLim) ∧
      st'.data.df = st.data.df ∧ (∀ r ∈ keepRegs, d.regs.get64 r = st.data.regs.get64 r) ∧
      SameOutside st.data.dmem d.dmem (InLim E loopLim)) st := by
  obtain ⟨-, h40, -⟩ := hA.p
  obtain ⟨G, hG, hGA, hgo, hev⟩ := tl_loop hR hp hpre hA
  refine ⟨G, hG, hGA, hev.monoR fun st' h => ?_⟩
  obtain ⟨d, hw, hm, hpc, hlo, hk, hso, hdf, hkr, hsoD⟩ := h
  refine ⟨d, hw, hm, hpc, ?_, hk, hso, hdf, hkr, hsoD⟩
  rw [groupsOut_succ (pre_arith hpre hG)]
  refine TreeFold.bytesAt_append (bytes_kept hso hgo fun i hi => out_before hpre hG h40 hGA.2.1
    (by rwa [groupsOut_length] at hi)) ?_
  rw [groupsOut_length, ← hGA.2.1]
  refine bytesAt_flatMap (c := 32) (fun _ => by simp [hashFromState, length_digestOf]) _ _
    fun j hj => ?_
  simp only [List.length_range] at hj
  rw [List.getElem_range, ← stW_eq, ← padSt_hash (inputJ_length hpre hG hj)]
  refine bytesAt_flatMap (c := 8) (fun _ => by simp [wordBytes]) _ _ fun i hi => ?_
  simp only [List.length_cons, List.length_nil] at hi
  rw [Hasher.add_ofNat_add]
  have hb := bytesAt_of_loadInt (hlo ⟨j, hj⟩ i hi)
  rw [← Hasher.wordBytes_ofBitVec, UInt64.ofBitVec_toBitVec] at hb
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact hb

end

end

end ProverAsm.Keccak.X64.HashMany
