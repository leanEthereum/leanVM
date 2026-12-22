module

public import ProverAsm.Keccak.X64.Layout
public import Elf.X64.Sym.Cfg.Frame

/-!
# From one symbolic run of the 4-way Keccak-f to the next

A run of the symbolic executor ends in a state `S` over the atoms of `env`; the next starts from a
state `T` over atoms of the machine it reached, `envOf env m` (its registers, flags, memory and
vector registers, `env`'s regions). `rebaseOk S T` is a closed check that `T` describes what `S`
does, a lane at a time:

- each register `T` knows is its atom, or what `S` knows it as, a value with no atom of the
  machine (`fixedSym`);
- `T`'s flags are atoms, it has no writes, `S`'s regions, labels, read-only regions, and bounds and
  known bytes `S` has, the known bytes in no write of `S`;
- each vector register `T` knows is its atoms, or the lanes of a 32-byte stack slot that `S` has
  in it.

`rebase`: then `m` is what `T` describes in `envOf env m`. `eval_inSym_envOf` and
`load_envOf`: a lane at a location in the next run's atoms has the value of the lane there at the
end of the run before.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The atoms of machine state `m`, with `env`'s regions, labels, variables and return address. -/
def envOf (env : Env) (m : MachineData) : Env :=
  { env with regs := fun r => m.regs.get64 r, flags := m.status, mem0 := m.dmem,
             zmms := fun r => m.zmms.get512 r, df := m.df }

/-- A value with no atom of the machine: literals, regions' bases, labels and operations on them. -/
def fixedSym : Sym → Bool
  | .lit _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => fixedSym a && fixedSym b
  | _ => false

/-- A register `T` knows (`v`): its atom, or a value with no atom of the machine that `S` knows it
as. -/
def regOk (S : SState) (r : Reg64) : Option Sym → Bool
  | none => true
  | some v => v == .reg r || (S.reg r == some v && fixedSym v)

/-- The 32-byte stack slot at `o` is in `S`'s frame. -/
def slotIn (S : SState) (o : Nat) : Bool :=
  match S.regions[0]? with
  | some n => decide (o + 32 ≤ n)
  | none => false

/-- A vector register `T` knows (`ls`): its atoms, or the lanes of a stack slot that `S` has in
it, four lanes. -/
def vregOk (S : SState) (r : RegMm) (ls : List Sym) : Bool :=
  ls == mkLanes 8 (Sym.vreg r) ||
    match ls, S.vreg r with
    | .load 0 o 8 :: _, some ls' =>
      ls == slotL o && slotIn S o && ls'.length == 4 &&
        (List.range 4).all fun j => vlaneAt ls' j == loadSym S.mem 0 (o + 8 * j) 8
    | _, _ => false

/-- Bytes `T` knows: `S` knows them, a value with no atom of the machine, in a region of `S` and in
no write of `S`. -/
def knownOk (S : SState) (w : Write) : Bool :=
  S.known.contains w && fixedSym w.v &&
    (match S.regions[w.r]? with
     | some n => decide (w.off + w.n ≤ n)
     | none => false) &&
    (List.range w.n).all fun i => (findWrite w.r (w.off + i) S.mem).isNone

/-- **`T` describes what `S` does**, over the atoms of the machine `S` describes. -/
def rebaseOk (S T : SState) : Bool :=
  allRegs.all (fun r => regOk S r (T.reg r)) &&
    T.flags == ⟨some .flagCF, some .flagZF, some .flagSF, some .flagOF⟩ &&
    T.mem.isEmpty && T.regions == S.regions && T.labels == S.labels &&
    T.bounds.all (fun b => S.bounds.contains b && fixedSym b.1) && T.aliases.isEmpty &&
    T.known.all (knownOk S) && T.roRegions == S.roRegions &&
    T.vregs.all fun e => vregOk S e.1 e.2

/-- A location's lane `j` is known at the end of a run: a known vector register, a stack slot in
the frame. -/
def locOk (S : SState) : Loc → Bool
  | .reg r => (S.vreg r).isSome
  | .slot o => slotIn S o

variable [Kraken.Labels] {env : Env} {S T : SState} {m : MachineData}

theorem eval_envOf_fixed (env : Env) (m : MachineData) :
    ∀ s : Sym, fixedSym s = true → s.eval (envOf env m) = s.eval env
  | .lit _, _ | .ptr _ _, _ | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [fixedSym, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_envOf_fixed env m a h.1, eval_envOf_fixed env m b h.2]

omit [Kraken.Labels] in
theorem mem_allRegs (r : Reg64) : r ∈ allRegs := by
  cases r <;> simp [allRegs]

omit [Kraken.Labels] in
theorem mem_of_vlookup {r : RegMm} {ls : List Sym} :
    ∀ {vs : List (RegMm × List Sym)}, vlookup r vs = some ls → (r, ls) ∈ vs
  | [], h => nomatch h
  | (r', ls') :: vs, h => by
    simp only [vlookup] at h
    split at h
    · subst_vars
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_vlookup h)

omit [Kraken.Labels] in
theorem vlaneAt_mkLanes (f : Nat → Sym) {n j : Nat} (h : j < n) : vlaneAt (mkLanes n f) j = f j := by
  simp [vlaneAt, mkLanes, h]

omit [Kraken.Labels] in
theorem vlaneAt_slotL (o : Nat) {j : Nat} (h : j < 4) : vlaneAt (slotL o) j = .load 0 (o + 8 * j) 8 := by
  simp [vlaneAt, slotL, h]

omit [Kraken.Labels] in
theorem vlaneAt_of_le {ls : List Sym} {j : Nat} (h : ls.length ≤ j) : vlaneAt ls j = .lit 0 := by
  simp [vlaneAt, h]

/-- `envOf env m` is well formed where `env` is and `m` is what `S` describes in it. -/
theorem wfRo_envOf (hm : Match env S m) (hwf : env.WFRo) : (envOf env m).WFRo where
  noWrap := hwf.noWrap
  mapped r b n hb i hi := by
    show (m.dmem.get? _).isSome
    rw [hm.mem r b n hb i hi, memByte_eq_ro hwf hb hi]
    rfl
  disjointOf := hwf.disjointOf

/-- **A load in the next run's atoms** has the value of the load at the end of the run before. -/
theorem load_envOf (hm : Match env S m) (hwf : env.WFRo) {r o n : Nat} {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hn : n ≤ 8) :
    (envOf env m).load r o n = (loadSym S.mem r o n).eval env := by
  have hmin : Match (envOf env m)
      { regs := [], flags := ⟨none, none, none, none⟩, mem := [], regions := [],
        roRegions := env.roRegions } m :=
    { regs := fun r v h => by simp [SState.reg] at h
      flags := by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h
      regions := fun r n h => by simp at h
      mem := fun _ _ _ _ _ _ => rfl
      labels := fun _ _ h => nomatch h
      bounds := fun _ _ h => nomatch h
      aliases := fun _ _ _ h => nomatch h
      outside := fun _ _ => rfl
      known := fun _ h => nomatch h
      roRegions := rfl
      vregs := fun _ _ h => nomatch h }
  have h1 := (hmin.load_mem0_ro (wfRo_envOf hm hwf) hb hle hn fun _ _ _ => rfl).1
  rw [(hm.loadSym_ro hwf hb hle hn).1] at h1
  exact (BitVec.eq_of_toNat_eq (by exact_mod_cast (Option.some.inj h1))).symm

/-- **A vector register's lane in the next run's atoms** has the value of its lane at the end of
the run before. -/
theorem vreg_envOf (hm : Match env S m) {r : RegMm} {ls : List Sym} (h : S.vreg r = some ls)
    {j : Nat} (hj : j < 8) : (Sym.vreg r j).eval (envOf env m) = (vlaneAt ls j).eval env :=
  hm.vregs r ls h j (show 64 * j < 512 by omega)

theorem slot_region (hm : Match env S m) {o : Nat} (h : slotIn S o = true) :
    ∃ b n, env.regions[0]? = some (b, n) ∧ o + 32 ≤ n := by
  unfold slotIn at h
  split at h
  · rename_i n hn
    obtain ⟨b, hb⟩ := hm.regions 0 n hn
    exact ⟨b, n, hb, of_decide_eq_true h⟩
  · exact nomatch h

/-- **Lane `j` at a location in the next run's atoms** has the value of the lane there at the end
of the run before. -/
theorem eval_inSym_envOf (hm : Match env S m) (hwf : env.WFRo) {L : Loc}
    (hL : locOk S L = true) {j : Nat} (hj : j < 4) :
    (inSym j L).eval (envOf env m) = (outSym S j L).eval env := by
  cases L with
  | reg r =>
    simp only [locOk, Option.isSome_iff_exists] at hL
    obtain ⟨ls, hls⟩ := hL
    simp only [inSym, outSym, hls, Option.getD_some]
    exact vreg_envOf hm hls (by omega)
  | slot o =>
    obtain ⟨b, n, hb, hn⟩ := slot_region hm hL
    exact load_envOf hm hwf hb (by omega) (by omega)

/-- **The next run's start describes the machine** the run before reached, over its atoms. -/
theorem rebase (hm : Match env S m) (hwf : env.WFRo) (h : rebaseOk S T = true) :
    Match (envOf env m) T m := by
  simp only [rebaseOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hregs, hfl⟩, hmem⟩, hrg⟩, hlab⟩, hbd⟩, hal⟩, hkn⟩, hro⟩, hvr⟩ := h
  have hwf' := wfRo_envOf hm hwf
  exact
    { regs := fun r v hv => by
        have := hregs r (mem_allRegs r)
        rw [hv] at this
        simp only [regOk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
        rcases this with rfl | ⟨hS, hfx⟩
        · rfl
        · rw [eval_envOf_fixed env m v hfx]
          exact hm.regs r v hS
      flags := by
        rw [hfl]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro b hb <;> cases hb <;> rfl
      regions := fun r n hr => hm.regions r n (hrg ▸ hr)
      mem := fun r b n hb i hi => by rw [hmem]; rfl
      labels := fun l r hl => hm.labels l r (hlab ▸ hl)
      bounds := fun x n hx => by
        have := hbd (x, n) hx
        simp only [List.contains_iff_mem] at this
        rw [eval_envOf_fixed env m x this.2]
        exact hm.bounds x n this.1
      aliases := fun x r o hx => by rw [hal] at hx; exact nomatch hx
      outside := fun _ _ => rfl
      known := fun w hw i hi => by
        have := hkn w hw
        simp only [knownOk, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
          List.mem_range, Option.isNone_iff_eq_none] at this
        obtain ⟨⟨⟨hwS, hfx⟩, hreg⟩, hno⟩ := this
        split at hreg
        · rename_i n hn
          obtain ⟨b, hb⟩ := hm.regions w.r n hn
          have hle := of_decide_eq_true hreg
          rw [eval_envOf_fixed env m _ hfx, ← hm.known w hwS i hi]
          show m.dmem.get? _ = _
          rw [Env.base_eq hb, Env.base_eq (env := envOf env m) hb,
            hm.mem w.r b n hb (w.off + i) (by omega)]
          unfold memByte
          rw [hno i hi]
        · exact nomatch hreg
      roRegions := hro.trans hm.roRegions
      vregs := fun r ls hl j hj => by
        have := hvr (r, ls) (mem_of_vlookup hl)
        simp only [vregOk, Bool.or_eq_true, beq_iff_eq] at this
        rcases this with rfl | hs
        · have : 64 * j < 512 := hj
          rw [vlaneAt_mkLanes _ (by omega)]
          rfl
        · split at hs
          · rename_i o _ ls' hS
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hs
            obtain ⟨⟨⟨hls, hin⟩, hlen⟩, hlanes⟩ := hs
            rw [hls]
            have hx := hm.vregs r ls' hS j hj
            by_cases hj4 : j < 4
            · rw [vlaneAt_slotL o hj4, hx, hlanes j hj4]
              obtain ⟨b, n, hb, hn⟩ := slot_region hm hin
              exact (load_envOf hm hwf hb (by omega) (by omega)).symm
            · rw [vlaneAt_of_le (by simp [slotL]; omega), hx, vlaneAt_of_le (by omega)]
              rfl
          · exact nomatch hs }

end

end ProverAsm.Keccak.X64
