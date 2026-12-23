module

public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Keccak.X64.Permute
public import ProverAsm.Keccak.X64.Full.Permute

/-!
# From a cut to a run of the 4-way Keccak-f, and back

The Keccak loops are proved over states of their own (`Layout.base`, `Full.base`: the frame as
region 0, the round constants as region 1, ...); a cut of `hash_many_from_state_uninit` has its
regions in its own order, over ghosts. Two bridges:

- `match_ren`: at a cut, the loop's start `T` describes the machine over the cut's environment with
  its regions renamed (`renEnv E π`, region `i` of `T` the cut's region `π[i]`) and `T`'s read-only
  regions, given a closed check (`renOk`) that each register, region, label, bound and known word of
  `T` is the cut's, renamed (`renSym`), `T` has no writes and its vector registers are atoms;
- `At2.reach`: a cut reached by any run (a loop's proof), given the cut's template at the end, the
  run's frame (the bytes it keeps mapped, the ranges it may write) and the same regions as the cut it
  started from.

`full_edge` and `loop_edge` are the two Keccak loops from a cut at their head: `Full.permute_spec`
and `permute_spec` over the cut's renamed environment, their frame in the cut's regions
(`inLim_renEnv`), each step within any `Rd` and `Wr` that hold the cut's regions (`renEnv_acc`)
and so under any step relation such steps lift to. What reaches the next cut from their end is
`At2.reach`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- `E` with its regions renamed: region `i` is `E`'s region `π[i]`, the read-only regions `ro`. -/
def renEnv (E : Env) (π : List Nat) (ro : List Nat) : Env :=
  { E with regions := π.map fun r => E.regions.getD r (0, 0), roRegions := ro }

/-- A value with no atom of the machine, its region pointers renamed by `π`. -/
def renSym (π : List Nat) : Sym → Option Sym
  | .lit n => some (.lit n)
  | .label l => some (.label l)
  | .ptr i o => π[i]?.map fun j => .ptr j o
  | .bin op w a b => match renSym π a, renSym π b with
    | some a', some b' => some (.bin op w a' b')
    | _, _ => none
  | _ => none

/-- `S` has the label of region `π[i]` in the register `r` where `T` has region `i`'s base. -/
def labelPtr (π : List Nat) (S : SState) (r : Reg64) : Sym → Bool
  | .ptr i 0 => match S.reg r with
    | some (.label l) => (π[i]?).any fun j => S.labels.lookup l == some j
    | _ => false
  | _ => false

/-- The cut's state `S` has `T`'s registers, regions, labels, bounds and known words, renamed by `π`;
`T` has atoms for flags and vector registers and no writes; `π` names distinct regions, a region
writable in the cut writable in `T`. -/
def renOk (π : List Nat) (S T : SState) : Bool :=
  allRegs.all (fun r => match T.reg r with
    | none => true
    | some v => v == .reg r || (renSym π v).any (fun v' => S.reg r == some v') ||
      labelPtr π S r v) &&
    T.flags == ⟨some .flagCF, some .flagZF, some .flagSF, some .flagOF⟩ && T.mem.isEmpty &&
    T.regions.zipIdx.all (fun e => (π[e.2]?).any fun j => S.regions[j]? == some e.1) &&
    T.labels.all (fun e => (π[e.2]?).any fun j => S.labels.lookup e.1 == some j) &&
    T.bounds.all (fun e => (renSym π e.1).any fun x => S.bounds.contains (x, e.2)) &&
    T.aliases.isEmpty &&
    T.known.all (fun w => (π[w.r]?).any fun j => (renSym π w.v).any fun v =>
      S.known.contains ⟨j, w.off, w.n, v⟩) &&
    T.vregs.all (fun e => e.2 == mkLanes 8 (Sym.vreg e.1)) &&
    π.Nodup && (List.range π.length).all fun i => T.roRegions.contains i ||
      !(S.roRegions.contains (π.getD i 0))

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem base_renEnv (E : Env) (π ro : List Nat) {i j : Nat} (h : π[i]? = some j) :
    (renEnv E π ro).base i = E.base j := by
  unfold Env.base renEnv
  simp only [List.getElem?_map, h, Option.map_some, Option.getD_some]
  cases hj : E.regions[j]? with
  | none => simp [List.getD_eq_getElem?_getD, hj]
  | some q => simp [List.getD_eq_getElem?_getD, hj]

theorem eval_renSym (E : Env) (π ro : List Nat) :
    ∀ {s s' : Sym}, renSym π s = some s' → s.eval (renEnv E π ro) = s'.eval E
  | .lit _, _, h => by simp only [renSym, Option.some.injEq] at h; subst h; rfl
  | .label _, _, h => by simp only [renSym, Option.some.injEq] at h; subst h; rfl
  | .ptr i o, _, h => by
    simp only [renSym] at h
    cases hj : π[i]? with
    | none => rw [hj] at h; cases h
    | some j =>
      rw [hj] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      show (renEnv E π ro).base i + _ = E.base j + _
      rw [base_renEnv E π ro hj]
  | .bin op w a b, _, h => by
    unfold renSym at h
    split at h
    · rename_i a' b' ha hb
      cases h
      show op.apply w (a.eval _) (b.eval _) = op.apply w (a'.eval _) (b'.eval _)
      rw [eval_renSym E π ro ha, eval_renSym E π ro hb]
    · cases h
  | .reg _, _, h | .var _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h
  | .vreg _ _, _, h | .un _ _ _, _, h | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h => by
    simp [renSym] at h

omit [Kraken.Labels] in
theorem regions_renEnv {E : Env} {π ro : List Nat} {i : Nat} {b : BitVec 64} {n : Nat}
    (h : (renEnv E π ro).regions[i]? = some (b, n)) :
    ∃ j, π[i]? = some j ∧ (E.regions[j]? = some (b, n) ∨ (E.regions[j]? = none ∧ b = 0 ∧ n = 0)) := by
  simp only [renEnv, List.getElem?_map] at h
  cases hj : π[i]? with
  | none => rw [hj] at h; cases h
  | some j =>
    rw [hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨j, rfl, ?_⟩
    cases he : E.regions[j]? with
    | none =>
      rw [List.getD_eq_getElem?_getD, he] at h
      simp only [Option.getD_none, Prod.mk.injEq] at h
      exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
    | some q =>
      rw [List.getD_eq_getElem?_getD, he] at h
      simp only [Option.getD_some] at h
      exact .inl (h ▸ rfl)

/-- **The loop's start at a cut**: the cut's machine `m`, over the cut's environment `E` (its atoms
`m`'s) with its regions renamed by `π`, is what `T` describes, given `renOk`. -/
theorem match_ren {E : Env} {S T : SState} {m : MachineData} {π : List Nat}
    (hm : Match E S m) (hwf : E.WFRo) (hregs : ∀ r, E.regs r = m.regs.get64 r)
    (hfl : E.flags = m.status) (hmem : E.mem0 = m.dmem) (hz : ∀ r, E.zmms r = m.zmms.get512 r)
    (h : renOk π S T = true) :
    Match (renEnv E π T.roRegions) T m ∧ (renEnv E π T.roRegions).WFRo := by
  simp only [renOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff,
    Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrg, hfT⟩, hmT⟩, hreg⟩, hlab⟩, hbd⟩, hal⟩, hkn⟩, hvr⟩, hnd⟩, hro⟩ := h
  have hwf' : (renEnv E π T.roRegions).WFRo := by
    refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_, fun r r' b b' n n' hr hne hb hb' => ?_⟩
    · obtain ⟨j, -, hj | ⟨-, rfl, rfl⟩⟩ := regions_renEnv hb
      · exact hwf.noWrap j b n hj
      · simp
    · obtain ⟨j, -, hj | ⟨-, rfl, rfl⟩⟩ := regions_renEnv hb
      · exact hwf.mapped j b n hj i hi
      · omega
    · obtain ⟨j, hj, hj1 | ⟨-, rfl, rfl⟩⟩ := regions_renEnv hb
      · obtain ⟨j', hj', hj2 | ⟨-, rfl, rfl⟩⟩ := regions_renEnv hb'
        · have hne' : j ≠ j' := fun he => by
            obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hj
            obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hj'
            exact hne (List.Nodup.getElem_inj (xs := π) hnd (hi := h1) (hj := h2) |>.mp
              (e1.trans (he ▸ e2.symm)))
          have hlt : r < π.length := by
            rcases Nat.lt_or_ge r π.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hj; cases hj
          have := hro r (List.mem_range.mpr hlt)
          simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at this
          rcases this with h | h
          · exact (hr (of_decide_eq_true h)).elim
          · rw [List.getD_eq_getElem?_getD, hj, Option.getD_some, hm.roRegions] at h
            exact hwf.disjointOf j j' b b' n n' h hne' hj1 hj2
        · exact .inr (by simp)
      · exact .inl (by simp)
  refine ⟨⟨fun r v hv => ?_, ?_, fun i n hi => ?_, fun r b n hb i hi => ?_, fun l i hl => ?_,
    fun x B hx => ?_, fun x r o hx => ?_, fun a _ => ?_, fun w hw i hi => ?_, rfl,
    fun r ls hl j hj => ?_, hm.df⟩, hwf'⟩
  · have := hrg r (mem_allRegs r)
    rw [hv] at this
    simp only [Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, beq_iff_eq] at this
    rcases this with (rfl | ⟨v', hv', hS⟩) | hl
    · exact (hregs r).symm
    · rw [hm.regs r v' hS, eval_renSym E π T.roRegions hv']
    · unfold labelPtr at hl
      split at hl
      · rename_i i
        split at hl
        · rename_i l hS
          obtain ⟨j, hj, hlj⟩ : ∃ j, π[i]? = some j ∧ S.labels.lookup l = some j := by
            cases hj : π[i]? with
            | none => rw [hj] at hl; cases hl
            | some j =>
              rw [hj] at hl
              exact ⟨j, rfl, by simpa using hl⟩
          rw [hm.regs r _ hS]
          show _ = (renEnv E π T.roRegions).base i + BitVec.ofInt 64 0
          rw [base_renEnv E π T.roRegions hj, hm.labels l j hlj]
          simp [Sym.eval]
        · cases hl
      · cases hl
  · rw [hfT]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro b hb <;> cases hb <;> exact hfl ▸ rfl
  · have := hreg (n, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi))
    obtain ⟨j, hj, hS⟩ := this
    obtain ⟨b, hb⟩ := hm.regions j n hS
    refine ⟨b, ?_⟩
    simp only [renEnv, List.getElem?_map, hj, Option.map_some, List.getD_eq_getElem?_getD, hb,
      Option.getD_some]
  · rw [hmT]
    show m.dmem.get? _ = E.mem0.get? _
    rw [hmem]
  · obtain ⟨j, hj, hS⟩ := hlab (l, i) (mem_of_lookup hl)
    rw [base_renEnv E π T.roRegions hj]
    exact hm.labels l j hS
  · obtain ⟨x', hx', hS⟩ := hbd (x, B) hx
    rw [eval_renSym E π T.roRegions hx']
    exact hm.bounds x' B (List.contains_iff_mem.mp hS)
  · rw [hal] at hx; cases hx
  · show m.dmem.get? a = E.mem0.get? a
    rw [hmem]
  · obtain ⟨j, hj, v', hv', hS⟩ := hkn w hw
    have := hm.known _ (List.contains_iff_mem.mp hS) i hi
    show E.mem0.get? ((renEnv E π T.roRegions).base w.r + _) = _
    rw [base_renEnv E π T.roRegions hj, eval_renSym E π T.roRegions hv']
    exact this
  · have := hvr (r, ls) (mem_of_vlookup hl)
    simp only at this
    subst this
    have : 64 * j < 512 := hj
    rw [vlaneAt_mkLanes _ (by omega)]
    show _ = Sym.eval (renEnv E π T.roRegions) (Sym.vreg r j)
    exact congrArg (lane64 · j) (hz r).symm

omit [Kraken.Labels] in
/-- The ranges of the renamed regions, in `E`'s. -/
theorem inLim_renEnv {E : Env} {π ro : List Nat} {lim : List (Nat × Nat × Nat)} {a : BitVec 64}
    (hex : ∀ q ∈ lim, ∃ j, π[q.1]? = some j ∧ (E.regions[j]?).isSome)
    (h : InLim (renEnv E π ro) lim a) :
    InLim E (lim.map fun q => (π.getD q.1 0, q.2.1, q.2.2)) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨j, hj, hb' | ⟨hn, -, -⟩⟩ := regions_renEnv hb
  · refine ⟨(j, q.2.1, q.2.2), List.mem_map.mpr ⟨q, hq, ?_⟩, b, sz, hb', h1, h2⟩
    rw [List.getD_eq_getElem?_getD, hj, Option.getD_some]
  · obtain ⟨j', hj', hs⟩ := hex q hq
    rw [hj] at hj'
    cases hj'
    rw [hn] at hs
    cases hs

omit [Kraken.Labels] in
/-- **The renamed environment's accesses are the cut's**: a byte of a renamed region is one of the
cut's region `π[i]`, a byte of a writable one of a region writable in the cut (`renOk`). -/
theorem renEnv_acc {Rd Wr : BitVec 64 → Prop} {A : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {π : List Nat} {T : SState} (hin : A.In Rd Wr g) (hok : renOk π A.S T = true) :
    (∀ q, (renEnv (A.env g d ret) π T.roRegions).Rd q → Rd q) ∧
      ∀ q, (renEnv (A.env g d ret) π T.roRegions).Wr q → Wr q := by
  simp only [renOk, Bool.and_eq_true, List.all_eq_true] at hok
  have hro := hok.2
  refine ⟨fun q ⟨r, b, n, hb, i, hi, he⟩ => ?_, fun q ⟨r, b, n, hb, hr, i, hi, he⟩ => ?_⟩ <;> subst he
  · obtain ⟨j, -, hj | ⟨-, -, rfl⟩⟩ := regions_renEnv hb
    · exact (hin j b n hj i hi).1
    · omega
  · obtain ⟨j, hj, hj' | ⟨-, -, rfl⟩⟩ := regions_renEnv hb
    · refine (hin j b n hj' i hi).2 fun hjro => hr ?_
      have hlt : r < π.length := by
        rcases Nat.lt_or_ge r π.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hj; cases hj
      have := hro r (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at this
      rcases this with h | h
      · exact of_decide_eq_true h
      · rw [List.getD_eq_getElem?_getD, hj, Option.getD_some] at h
        exact (h hjro).elim
    · omega

end

/-! ## A cut reached by a run -/

@[expose] public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem regions_eq (hrs : B.rs = A.rs) (hg : ∀ p ∈ A.rs, g' p.1 = g p.1) :
    B.regions g' = A.regions g := by
  unfold Cut.regions
  rw [hrs]
  exact List.map_congr_left fun p hp => by rw [hg p hp]

/-- **A cut reached by a run**: `B` at the run's end, given its template there, its regions,
read-only regions and born regions `A`'s (same bases), the fixed ghosts kept, the bytes the run
keeps mapped and the bytes it may change (`R`) in `B`'s dirty ranges or heap part. -/
theorem At2.reach (hA : At2 k m0 fsz Out H A P g st) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born)
    (hg : ∀ p ∈ A.rs, g' p.1 = g p.1) (hlow : ∀ j < 18, g' j = g j)
    (hkept : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hcov : ∀ a, InLim (A.envAt k g st.data) A.dirty a ∨ H g a ∨ R a →
      InLim (B.envAt k g' st'.data) B.dirty a ∨ H' g' a)
    (hm : Match (B.envAt k g' st'.data) B.S st'.data) (hP : P' g' st'.data) :
    At2 k m0 fsz Out H' B P' g' st' := by
  have hR : B.regions g' = A.regions g := regions_eq hrs hg
  have hRe : (B.envAt k g' st'.data).regions = (A.envAt k g st.data).regions := hR
  have hroe : (B.envAt k g' st'.data).roRegions = (A.envAt k g st.data).roRegions := hro
  refine ⟨hpc, hA.fixed.of_low hlow, ⟨fun r b n h => hA.wf.noWrap r b n (hRe ▸ h),
    fun r b n h i hi => hkept _ (hA.wf.mapped r b n (hRe ▸ h) i hi),
    fun r r' b b' n n' hr hne h h' => hA.wf.disjointOf r r' b b' n n' (hroe ▸ hr) hne (hRe ▸ h)
      (hRe ▸ h')⟩, hm, hA.kept.trans hkept, (hA.frame.trans hso).mono fun a h => ?_,
    fun r b n h hb => hA.outer r b n (hR ▸ h) (hborn ▸ hb),
    fun r hr b n h => hA.born r (hborn ▸ hr) b n (hR ▸ h), hP⟩
  rcases h with (h | h | h | h) | h
  · exact (hcov a (.inl h)).elim .inl fun h => .inr (.inl h)
  · exact (hcov a (.inr (.inl h))).elim .inl fun h => .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact (hcov a (.inr (.inr h))).elim .inl fun h => .inr (.inl h)

/-! ## The Keccak loops from a cut -/

open ProverAsm.Model.Keccak in
/-- **The whole-block loop from a cut at its head**: the cut's machine runs the loop; over the
cut's environment renamed (`E`), the lanes after it are `keccakF1600` of each state's; each step
within `Rd` and `Wr`, which hold the cut's regions, and so under any `tr` such steps lift to. -/
theorem full_edge {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {p : Nat} (hp : Placed code p)
    (hA : At2 p m0 fsz Out H A P g st) (hin : A.In Rd Wr g)
    (hi : A.i = Full.fullOff) {π : List Nat} (hok : renOk π A.S (Full.startA 0) = true)
    (hrc : RcOk 24 (renEnv (A.envAt p g st.data) π (Full.startA 0).roRegions))
    (hpar : parV (renEnv (A.envAt p g st.data) π (Full.startA 0).roRegions) Full.parReg =
      parities avx2Ops (lanesV (renEnv (A.envAt p g st.data) π (Full.startA 0).roRegions)
        Full.inLoc)) :
    Eventually tr (fun st' =>
      let E := renEnv (A.envAt p g st.data) π (Full.startA 0).roRegions
      (envOf E st'.data).WFRo ∧ Match (envOf E st'.data) (Full.startA 12) st'.data ∧
      st'.pc = Host.addrOf (p + (Full.fullOff + 439)) ∧
      (∀ j : Fin 4, proj j (lanesV (envOf E st'.data) Full.inLoc) =
        keccakF1600 (proj j (lanesV E Full.inLoc))) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InLim E Full.fullLim) ∧
      st'.data.df = st.data.df ∧ ∀ r ∈ Full.keepRegs, st'.data.regs.get64 r = st.data.regs.get64 r)
      st := by
  obtain ⟨hm', hwf'⟩ := match_ren hA.m hA.wf (fun _ => rfl) rfl rfl (fun _ => rfl) hok
  obtain ⟨hR, hW⟩ := renEnv_acc (d := st.data) (ret := (Host.addrOf (p + A.ret)).toBitVec) hin hok
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (p + Full.fullOff) := hi ▸ hA.pc
  subst hpc
  exact (((Full.permute_spec hp hwf' hrc hm' hpar).accMono hR hW).of_imp hlift).monoR
    fun st' ⟨hw, _, hm, hpc, hL, _, hk, hso, hdf, hkr⟩ => ⟨hw, hm, hpc, hL, hk, hso, hdf, hkr⟩

open ProverAsm.Model.Keccak in
/-- **The loop of the last block from a cut at its head**: the cut's machine runs the loop and the
block after it; the output (region 6 of the renamed environment `E`) then holds the first four lanes
of `keccakF1600` of each state; each step within `Rd` and `Wr`, which hold the cut's regions, and
so under any `tr` such steps lift to. -/
theorem loop_edge {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {p : Nat} (hp : Placed code p)
    (hA : At2 p m0 fsz Out H A P g st) (hin : A.In Rd Wr g)
    (hi : A.i = loopOff) {π : List Nat} (hok : renOk π A.S (startA 0) = true)
    (hrc : RcOk 22 (renEnv (A.envAt p g st.data) π (startA 0).roRegions))
    (hpar : parV (renEnv (A.envAt p g st.data) π (startA 0).roRegions) parReg =
      parities avx2Ops (lanesV (renEnv (A.envAt p g st.data) π (startA 0).roRegions) inLoc)) :
    Eventually tr (fun st' =>
      let E := renEnv (A.envAt p g st.data) π (startA 0).roRegions
      ∃ d : MachineData, (envOf E d).WFRo ∧ Match (envOf E d) outC st'.data ∧
      PcOk (envOf E d) exitC (Host.addrOf (p + postOff + postBlk.length)) st' ∧
      (∀ (j : Fin 4) (i : Nat) (hi4 : i < 4),
        Mem.loadInt st'.data.dmem (E.base 6 + BitVec.ofNat 64 (32 * j + 8 * i)) 8 =
          some (((keccakF1600 (proj j (lanesV E inLoc)))[i]'(by omega)).toNat :
            Int)) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InLim E postLim) ∧
      st'.data.df = st.data.df ∧ (∀ r ∈ keepRegs, d.regs.get64 r = st.data.regs.get64 r) ∧
      SameOutside st.data.dmem d.dmem (InLim E loopLim))
      st := by
  obtain ⟨hm', hwf'⟩ := match_ren hA.m hA.wf (fun _ => rfl) rfl rfl (fun _ => rfl) hok
  obtain ⟨hR, hW⟩ := renEnv_acc (d := st.data) (ret := (Host.addrOf (p + A.ret)).toBitVec) hin hok
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (p + loopOff) := hi ▸ hA.pc
  subst hpc
  exact ((permute_spec hp hwf' hrc hm' hpar).accMono hR hW).of_imp hlift

end

end ProverAsm.Keccak.X64.HashMany
