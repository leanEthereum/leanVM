module

public import ProverAsm.Keccak.X64.HashMany.BlockFull

/-!
# The 4-way Keccak-f of a whole block, from its head to after it

From `fullC` (`FullP`: block `b`'s lanes XORed into the four states, at `Full.inLoc`) the machine
runs the 4-way Keccak-f (`full_edge`, over `fullC`'s environment with `Full.base`'s regions renamed
by `πF`: the frame, the round constants, the two masks) and reaches `backC` (`At2.reach`) with
`BackP`: each state's lanes the first `b + 1` blocks absorbed.

- `full_back`: from `fullC` to `backC`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open LeanVM.Protocol.KeccakHash (rate)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- `Full.base`'s regions in `fullC`'s: the frame, the round constants, the two masks. -/
def πF : List Nat := [9, 2, 3, 4]

/-- A value of ghosts, regions' bases and labels only. -/
def pureS : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => pureS a && pureS b
  | .un _ _ a => pureS a
  | _ => false

/-- `fullC`'s word `w`: of ghosts, regions' bases and labels, and in the frame outside the 4-way
Keccak-f's spill slots (`Full.fullLim`). -/
def keptWord (w : Write) : Bool :=
  pureS w.v && w.off + w.n ≤ sizeAt fullC.toCut w.r &&
    (w.r != 9 || Full.fullLim.all fun q => w.off + w.n ≤ q.2.1 || q.2.2 ≤ w.off)

section
variable [Kraken.Labels]

/-- **After the 4-way Keccak-f**: block `b` of group `G` absorbed, each state's lanes at
`Full.inLoc`. -/
def BackP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G b, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ BytesAt d.dmem (reg m0 .r8) (groupsOut m0 G) ∧
      136 * (b + 1) ≤ lenN m0 ∧ BlockAt m0 g G b ∧
      ∀ (i : Fin 25), ∀ j < 4, laneIn d (g 40) j Full.inLoc[i] =
        laneAt (absorbBlocks keccakF (inputJ m0 G j) (b + 1) (stW m0)) i

end

end

theorem full_ren : renOk πF fullC.S (Full.startA 0) = true := by decide +kernel

theorem rc_words : ∀ i < 24, (⟨2, 8 * i, 8, .lit (leWord rcBytes i)⟩ : Write) ∈ fullC.words := by
  decide +kernel

theorem rc_vals : ∀ i < 24, BitVec.ofNat 64 (leWord rcBytes i) = (keccakRC.getD i 0).toBitVec := by
  decide +kernel

theorem full_words : fullC.words.all keptWord = true := by decide +kernel

theorem full_labels : fullC.labels.all (fun p => fullC.labels.lookup p.1 == some p.2) = true := by
  decide +kernel

public section

section
variable [Kraken.Labels]

theorem eval_pure {E1 E2 : Env} (hv : E1.vars = E2.vars) (hr : E1.regions = E2.regions) :
    ∀ {s : Sym}, pureS s = true → s.eval E1 = s.eval E2
  | .lit _, _ | .label _, _ => rfl
  | .var _, _ => by simp [Sym.eval, hv]
  | .ptr _ _, _ => by simp [Sym.eval, Env.base, hr]
  | .bin op w a b, h => by
    simp only [pureS, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_pure hv hr h.1, eval_pure hv hr h.2]
  | .un op w a, h => by
    simp only [pureS] at h
    simp only [Sym.eval, eval_pure hv hr h]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [pureS] at h

/-- **A known word of eight bytes** loads as its value. -/
theorem load_known {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {r off : Nat} {v : Sym} (hw : (⟨r, off, 8, v⟩ : Write) ∈ S.known) :
    E.load r off 8 = v.eval E := by
  unfold Env.load
  rw [List.map_congr_left (g := fun i => byteOf (v.eval E) (0 + i)) fun i hi => by
    have := hm.known _ hw i (List.mem_range.mp hi)
    simp only at this
    rw [this, Nat.zero_add]; rfl, ofBytes_byteOf]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (v.eval E).isLt]
  simp

theorem eval_vreg_renEnv (E : Env) (π ro : List Nat) (r : RegMm) (j : Nat) :
    (Sym.vreg r j).eval (renEnv E π ro) = lane64 (E.zmms r) j := rfl

omit [Kraken.Labels] in
theorem load_renEnv {E : Env} {π ro : List Nat} {i j : Nat} (h : π[i]? = some j) (o n : Nat) :
    (renEnv E π ro).load i o n = E.load j o n := by
  unfold Env.load
  rw [base_renEnv E π ro h]
  rfl

/-- A lane over the renamed environment is the machine's. -/
theorem inSym_renEnv {E : Env} {d : MachineData} (hmem : E.mem0 = d.dmem)
    (hz : ∀ r, E.zmms r = d.zmms.get512 r) {ro : List Nat} (j : Nat) (L : Loc) :
    (inSym j L).eval (renEnv E πF ro) = laneIn d (E.base 9) j L := by
  cases L with
  | reg r => show lane64 (E.zmms r) j = _; rw [hz]; rfl
  | slot o =>
    show (renEnv E πF ro).load 0 (o + 8 * j) 8 = _
    rw [load_renEnv (show πF[0]? = some 9 from rfl)]
    show _ = ldOff d.dmem (E.base 9) (o + 8 * j) 8
    unfold Env.load ldOff
    rw [hmem]

/-- A lane over the renamed environment's atoms at the run's end is the machine's. -/
theorem inSym_envOf {E : Env} {d : MachineData} {ro : List Nat} (j : Nat) (L : Loc) :
    (inSym j L).eval (envOf (renEnv E πF ro) d) = laneIn d (E.base 9) j L := by
  cases L with
  | reg r => rfl
  | slot o =>
    show (envOf (renEnv E πF ro) d).load 0 (o + 8 * j) 8 = ldOff d.dmem (E.base 9) (o + 8 * j) 8
    unfold Env.load ldOff
    rw [show (envOf (renEnv E πF ro) d).base 0 = (renEnv E πF ro).base 0 from rfl,
      base_renEnv E πF ro (show πF[0]? = some 9 from rfl)]
    rfl

omit [Kraken.Labels] in
theorem laneAt_lt {s : KeccakState} {i : Nat} (hi : i < 25) : laneAt s i = s[i].toBitVec := by
  simp [laneAt, hi]

end

/-- The four states' lanes of `FullP`, lane `i` of state `j`. -/
def preV [Kraken.Labels] (m0 : MachineData) (G b : Nat) : Vector (Vector UInt64 4) 25 :=
  Vector.ofFn fun i => Vector.ofFn fun j => (preState m0 G b j)[i]

theorem proj_preV [Kraken.Labels] (m0 : MachineData) (G b : Nat) (j : Fin 4) :
    proj j (preV m0 G b) = preState m0 G b j :=
  Vector.ext fun i hi => by simp [proj, preV]

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the 4-way Keccak-f's head to after it.** -/
theorem full_back {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) fullC (FullP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr
      (fun st' => At2 k m0 48 (Out S m0) (outH m0) backC (BackP m0) g st' ∧ NoNew m0 st'.data)
      st := by
  obtain ⟨hdf, h40, hst, G, b, hG, hGA, hout, hb, hBA, hl, hpar⟩ := hA.p
  have h9 : (fullC.envAt k g st.data).base 9 = g 40 :=
    Env.base_eq (env := fullC.envAt k g st.data) (block_region9 (g := g))
  have hL : lanesV (renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions) Full.inLoc =
      preV m0 G b := by
    refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
    simp only [lanesV, preV, Vector.getElem_ofFn]
    rw [inSym_renEnv rfl (fun _ => rfl), h9, hl ⟨i, hi⟩ j hj]
    show UInt64.ofBitVec (laneAt (preState m0 G b j) i) = _
    rw [laneAt_lt hi]
    rfl
  have hrc : RcOk 24 (renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions) := by
    intro i hi
    rw [load_renEnv (show πF[1]? = some 2 from rfl), load_known hA.m (rc_words i hi)]
    exact rc_vals i hi
  have hP : parV (renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions) Full.parReg =
      parities avx2Ops (lanesV (renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions)
        Full.inLoc) := by
    rw [hL]
    refine Vector.ext fun x hx => Vector.ext fun j hj => ?_
    simp only [parV, parities, xor5, vecOps, preV, Vector.getElem_ofFn]
    simp only [eval_vreg_renEnv, show (fullC.envAt k g st.data).zmms = fun r => st.data.zmms.get512 r
      from rfl]
    rw [hpar ⟨x, hx⟩ j hj]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    generalize preState m0 G b j = s
    simp only [laneAt_lt (s := s) (i := x) (by omega), laneAt_lt (s := s) (i := x + 5) (by omega),
      laneAt_lt (s := s) (i := x + 10) (by omega), laneAt_lt (s := s) (i := x + 15) (by omega),
      laneAt_lt (s := s) (i := x + 20) (by omega), ← UInt64.toBitVec_xor]
  have hr9 : (fullC.envAt k g st.data).regions[9]? = some (g 40, 3136) := block_region9
  have hwf := hA.wf
  -- The bytes the 4-way Keccak-f may write: its spill slots in the frame.
  have hlim : ∀ a, InLim (renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions)
      Full.fullLim a → ∃ q ∈ Full.fullLim, (g 40).toNat + q.2.1 ≤ a.toNat ∧
        a.toNat < (g 40).toNat + q.2.2 := by
    intro a h
    obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := inLim_renEnv (fun q hq => ⟨9, by
      simp only [Full.fullLim, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl, by rw [hr9]; rfl⟩) h
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    have h0 : q0.1 = 0 := by
      simp only [Full.fullLim, List.mem_cons, List.not_mem_nil, or_false] at hq0
      rcases hq0 with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [h0, show πF.getD 0 0 = 9 from rfl, hr9] at hb'
    cases hb'
    exact ⟨q0, hq0, h1, h2⟩
  have hfl : ∀ q ∈ Full.fullLim, q.2.2 ≤ 3136 := by decide
  have hnw9 := hwf.noWrap 9 _ _ hr9
  refine (full_edge hR.lift hp hA (block_in hpre hA rfl rfl rfl h40 hG hBA hb) rfl full_ren hrc
    hP).monoR fun st' h => ?_
  obtain ⟨-, hm', hpc, hL', hk, hso, hdf', hkr⟩ := h
  have hEb : (backC.envAt k g st'.data).regions = (fullC.envAt k g st.data).regions := rfl
  refine ⟨?_, hn.of_regions hwf rfl hso fun a h => by
    obtain ⟨q, hq, h1, h2⟩ := hlim a h
    have := hfl q hq
    exact ⟨9, g 40, 3136, hr9, by omega, by omega⟩⟩
  refine At2.reach hA (by rw [hpc]; rfl) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hk hso ?_ ?_ ?_
  · rintro a (h | h | h)
    · exact .inl (inLim_of_regions hEb h)
    · exact .inr h
    · obtain ⟨q, hq, h1, h2⟩ := hlim a h
      have := hfl q hq
      exact .inl ⟨(9, 0, 3136), by simp [backC], g 40, 3136, hr9, by dsimp only; omega,
        by dsimp only; omega⟩
  · refine Cut2.match_of ?_ ?_ ?_ (fun p hp => by cases hp) ?_ ?_
    · intro p hp
      simp only [backC, fullRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · rw [hm'.regs .rsp _ rfl]
        show (renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions).base 0 + _ = _ + _
        rw [base_renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions (show πF[0]? = some 9 from rfl)]
        rfl
      · rw [hkr _ (by simp [Full.keepRegs]), hA.m.regs _ _ rfl]; exact eval_pure rfl rfl rfl
      · rw [hm'.regs .rdi _ rfl]; rfl
      · rw [hm'.regs .rcx _ rfl]
        show (renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions).base 1 + _ = _ + _
        rw [base_renEnv (fullC.envAt k g st.data) πF (Full.startA 0).roRegions (show πF[1]? = some 2 from rfl)]
        rfl
      all_goals (rw [hkr _ (by simp [Full.keepRegs]), hA.m.regs _ _ rfl]; exact eval_pure rfl rfl rfl)
    · intro w hw i hi
      have hkw := List.all_eq_true.mp full_words w hw
      simp only [keptWord, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
        List.all_eq_true] at hkw
      obtain ⟨⟨hpure, hsz⟩, hr⟩ := hkw
      obtain ⟨b2, n2, hb2, hn2⟩ := regions_of_sizeAt (g := g) hsz (by omega)
      have hnw2 := hwf.noWrap _ _ _ hb2
      have hto : ((fullC.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)).toNat =
          b2.toNat + (w.off + i) := by
        rw [Env.base_eq (env := fullC.envAt k g st.data) hb2, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      show st'.data.dmem.get? ((fullC.envAt k g st.data).base w.r + _) =
        some (byteOf (w.v.eval (backC.envAt k g st'.data)) i)
      rw [hso _ fun hin => ?_]
      · rw [eval_pure (E1 := backC.envAt k g st'.data) (E2 := fullC.envAt k g st.data) rfl rfl hpure]
        exact hA.m.known w hw i hi
      · obtain ⟨q, hq, h1, h2⟩ := hlim _ hin
        rw [hto] at h1 h2
        have := hfl q hq
        by_cases h9w : w.r = 9
        · have := (hr.resolve_left fun h => h h9w) q hq
          rw [h9w, show (fullC.regions g)[9]? = some (g 40, 3136) from block_region9] at hb2
          cases hb2
          omega
        · have hd := hwf.disjointOf 9 w.r (g 40) b2 3136 n2 (show 9 ∉ fullC.ro by decide)
            (Ne.symm h9w) hr9 hb2
          omega
    · intro p hp
      have := List.all_eq_true.mp full_labels p hp
      simp only [beq_iff_eq] at this
      exact hA.m.labels p.1 p.2 this
    · intro p hp
      simp only [backC, List.mem_map] at hp
      obtain ⟨r, -, rfl⟩ := hp
      intro j hj
      rw [vlaneAt_mkLanes _ (by have : 64 * j < 512 := hj; omega)]
      rfl
    · intro q hq
      simp only [backC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact At2.bounds_align hA (by simp [fullC, frameC]) hEb
  · refine ⟨hdf'.trans hdf, h40, hst, G, b, hG, hGA, bytes_kept hso hout fun i hi hin => ?_, hb, hBA,
      fun i j hj => ?_⟩
    · obtain ⟨q, hq, h1, h2⟩ := hlim _ hin
      refine frame_not_out hpre (by rw [← h40]; exact hr9) (i := i) (by
        rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega)
        ⟨(9, 0, 3136), by simp, g 40, 3136, hr9, by dsimp only; omega,
          by have := hfl q hq; dsimp only; omega⟩
    · have hab : absorbBlocks keccakF (inputJ m0 G j) (b + 1) (stW m0) =
          keccakF1600 (preState m0 G b j) := by
        rw [absorbBlocks_succ_last, preState, keccakF_eq]
        rfl
      have h := hL' ⟨j, hj⟩
      rw [hL, proj_preV] at h
      rw [hab, laneAt_lt i.isLt, ← h, proj_getElem]
      simp only [lanesV, Vector.getElem_ofFn, Fin.getElem_fin, inSym_envOf, h9]

end

end

end ProverAsm.Keccak.X64.HashMany
