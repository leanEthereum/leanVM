module

public import ProverAsm.Keccak.X64.HashMany.PadStep

/-!
# The last block's 4-way Keccak-f

From the last block's loop (`tlC`, `TlP`: each state before its last permutation, `padSt`, at
`inLoc`) the machine runs the loop and the block after it (`loop_edge`, over `tlC`'s environment
with `startA`'s regions renamed by `πT`): the group's 128 bytes of `out` (ghost 33) then hold the
first four lanes of `keccakF1600` of each state.

- `tl_ren`: the loop's start renamed into `tlC`'s regions (`πT`);
- `tl_loop`: from `tlC` to the block's end.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

theorem tl_ren : renOk πT tlC.S (startA 0) = true := by decide +kernel

theorem tl_rc_vals : ∀ i < 22, BitVec.ofNat 64 (leWord rcBytes i) = (keccakRC.getD i 0).toBitVec := by
  decide +kernel

theorem tl_rc_words : ∀ i < 22, (⟨2, 8 * i, 8, .lit (leWord rcBytes i)⟩ : Write) ∈ tlC.words := by
  decide +kernel

public section

/-- The four states of `TlP`, lane `i` of state `j`. -/
@[expose] def padV [Kraken.Labels] (m0 : MachineData) (G : Nat) : Vector (Vector UInt64 4) 25 :=
  Vector.ofFn fun i => Vector.ofFn fun j => (padSt m0 G j)[i]

theorem proj_padV [Kraken.Labels] (m0 : MachineData) (G : Nat) (j : Fin 4) :
    proj j (padV m0 G) = padSt m0 G j :=
  Vector.ext fun i hi => by simp [proj, padV]

/-- A lane over an environment renamed with the frame (region 9) first is the machine's. -/
theorem inSym_ren9 [Kraken.Labels] {E : Env} {d : MachineData} (hmem : E.mem0 = d.dmem)
    (hz : ∀ r, E.zmms r = d.zmms.get512 r) {π ro : List Nat} (hπ : π[0]? = some 9) (j : Nat)
    (L : Loc) : (inSym j L).eval (renEnv E π ro) = laneIn d (E.base 9) j L := by
  cases L with
  | reg r => show lane64 (E.zmms r) j = _; rw [hz]; rfl
  | slot o =>
    show (renEnv E π ro).load 0 (o + 8 * j) 8 = _
    rw [load_renEnv hπ]
    show _ = ldOff d.dmem (E.base 9) (o + 8 * j) 8
    unfold Env.load ldOff
    rw [hmem]

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The last block's 4-way Keccak-f**: from `tlC`, the loop and the block after it; the group's
128 bytes of `out` (ghost 33) then hold the first four lanes of `keccakF1600` of each state. -/
theorem tl_loop {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) tlC (TlP m0) g st) :
    ∃ G, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧
      BytesAt st.data.dmem (reg m0 .r8) (groupsOut m0 G) ∧ Eventually tr (fun st' =>
      let E := renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions
      ∃ d : MachineData, (envOf E d).WFRo ∧ Match (envOf E d) outC st'.data ∧
      PcOk (envOf E d) exitC (Host.addrOf (k + postOff + postBlk.length)) st' ∧
      (∀ (j : Fin 4) (i : Nat) (hi4 : i < 4),
        Mem.loadInt st'.data.dmem (g 33 + BitVec.ofNat 64 (32 * j + 8 * i)) 8 =
          some (((keccakF1600 (padSt m0 G j))[i]'(by omega)).toNat : Int)) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InLim E postLim) ∧
      st'.data.df = st.data.df ∧ (∀ r ∈ keepRegs, d.regs.get64 r = st.data.regs.get64 r) ∧
      SameOutside st.data.dmem d.dmem (InLim E loopLim)) st := by
  obtain ⟨-, h40, h64, -, G, hG, hGA, hgo, hl, hpar⟩ := hA.p
  have hin : tlC.In (hashManyRd S m0) (hashManyWr S m0) g :=
    in_slot hpre hA (X := [(33, 128)]) rfl rfl (by decide) h40 h64 fun j p hp => by
      match j, hp with
      | 0, hp =>
        cases hp
        exact ⟨128 * G, hGA.2.1, by unfold outLenN at hG; omega⟩
      | _ + 1, hp => simp at hp
  have h9 : (tlC.envAt k g st.data).base 9 = g 40 :=
    Env.base_eq (env := tlC.envAt k g st.data) (show (tlC.regions g)[9]? = some (g 40, 3136) from rfl)
  have h11 : (tlC.envAt k g st.data).base 11 = g 33 :=
    Env.base_eq (env := tlC.envAt k g st.data) (show (tlC.regions g)[11]? = some (g 33, 128) from rfl)
  have hL : lanesV (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) inLoc = padV m0 G := by
    refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
    simp only [lanesV, padV, Vector.getElem_ofFn]
    rw [inSym_ren9 rfl (fun _ => rfl) (show πT[0]? = some 9 from rfl), h9, hl ⟨i, hi⟩ j hj]
    show UInt64.ofBitVec (laneAt (padSt m0 G j) i) = _
    generalize padSt m0 G j = s
    rw [laneAt_lt hi]
    rfl
  have hrc : RcOk 22 (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) := by
    intro i hi
    rw [load_renEnv (show πT[1]? = some 2 from rfl), load_known hA.m (tl_rc_words i hi)]
    exact tl_rc_vals i hi
  have hP : parV (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) parReg =
      parities avx2Ops (lanesV (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) inLoc) := by
    rw [hL]
    refine Vector.ext fun x hx => Vector.ext fun j hj => ?_
    simp only [parV, parities, xor5, vecOps, padV, Vector.getElem_ofFn]
    simp only [eval_vreg_renEnv, show (tlC.envAt k g st.data).zmms = fun r => st.data.zmms.get512 r
      from rfl]
    rw [hpar ⟨x, hx⟩ j hj]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    generalize padSt m0 G j = s
    simp only [laneAt_lt (s := s) (i := x) (by omega), laneAt_lt (s := s) (i := x + 5) (by omega),
      laneAt_lt (s := s) (i := x + 10) (by omega), laneAt_lt (s := s) (i := x + 15) (by omega),
      laneAt_lt (s := s) (i := x + 20) (by omega), ← UInt64.toBitVec_xor]
  refine ⟨G, hG, hGA, hgo, (loop_edge hR.lift hp hA hin rfl tl_ren hrc hP).monoR fun st' h => ?_⟩
  obtain ⟨d, hw, hm, hpc, hout, hk, hso, hdf, hkr, hsoD⟩ := h
  refine ⟨d, hw, hm, hpc, fun j i hi4 => ?_, hk, hso, hdf, hkr, hsoD⟩
  have := hout j i hi4
  rwa [base_renEnv _ _ _ (show πT[6]? = some 11 from rfl), h11, hL, proj_padV] at this

end

end

end ProverAsm.Keccak.X64.HashMany
