module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Exit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit

/-!
# `placed`: from the entry to the first `add`

The steps from the entry to the loop's head (`entry_step`), at the loop's head (`l_step`: the return at `c = 8`, a
write that misses the limb, the body), and in the body up to the first `add` (`b_step` to `p1_step`): the
accumulated form moved to the frame's 72, the key `[min(f, k + 43), max(f, k + 43)]` and the leaf of
`prod(f, out(k), 0)` from two `malloc`s, the product a record at the frame's 136, and their sum at the frame's 40.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape live_pairwise formW leafW keyW)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

/-- `k`, the entry's RCX. -/
abbrev kOf (m0 : MachineData) : Nat := (reg m0 .rcx).toNat

/-- The ghosts at the loop's head: `c`. -/
def GL (c : Nat) (g : Nat → BitVec 64) : Prop := g 22 = BitVec.ofNat 64 c

/-- The ghosts in the body: `c` and `f = place[c]`. -/
def GB (place : List Nat) (c : Nat) (g : Nat → BitVec 64) : Prop :=
  g 22 = BitVec.ofNat 64 c ∧ g 23 = BitVec.ofNat 64 (place.getD c 0)

/-- The ghosts with the key of `prod(f, out(k), 0)`. -/
def GK (place : List Nat) (k c : Nat) (g : Nat → BitVec 64) : Prop :=
  GB place c g ∧ g 55 = BitVec.ofNat 64 (min (place.getD c 0) (k + 43)) ∧
    g 56 = BitVec.ofNat 64 (max (place.getD c 0) (k + 43))

/-- The sum after the first `add`: the accumulated form and `prod(f, out(k), 0)`. -/
def sum1 (place : List Nat) (fb : FormRs) (k c : Nat) : FormRs :=
  (accF place fb k c).add (prod (place.getD c 0) (keccakOutRs + k) 0)

theorem sum1_ne (place : List Nat) (fb : FormRs) (k c : Nat) : (sum1 place fb k c).terms ≠ [] :=
  add_ne_nil _ (by simp [prod, FormRs.term])

/-- A height-`0` form has at most eleven terms. -/
theorem base_len {d : DataMem} {a : BitVec 64} {f : FormRs} {t : Option Node} (hf : FormAt d a f t)
    (hh : HeightsAt d a 1 0) : f.terms.length ≤ 11 := by
  match t, hf with
  | none, hf => rw [hf.2.2]; simp
  | some ⟨b, ks, es⟩, hf =>
    obtain ⟨h, -, h8, -, hn, hent⟩ := hf
    obtain ⟨x, hx, hle⟩ := hh 0 (by omega)
    have hx0 : x = 0 := by omega
    subst hx0
    have hh0 : h = 0 := usize_eq h8 (by simpa using hx)
    subst hh0
    rw [NodeAt.eq_def] at hn
    have hes : es = [] := hn.2.2.2.2.1 rfl
    subst hes
    have hlen := entries_length_mk b ks []
    rw [hent] at hlen
    have := hn.1
    simp at hlen
    omega

theorem blkIn_shortP [Kraken.Labels] {N : Nat} {c : Cut2} (h : c.rs.length ≤ N) (hb0 : c.born = [])
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} : BlkIn N c g L := fun j hj b sz hb => by
  have := regions_lt (B := c.toCut) hb
  rw [hb0] at hj
  simp only [List.not_mem_nil, or_false] at hj
  omega

theorem ult_apply (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem eq_apply (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = (a == b) := by
  simp [CmpOp.apply, low]

theorem minS_toNat [Kraken.Labels] (env : Env) (x y : Sym) :
    ((minS x y).eval env).toNat = min (x.eval env).toNat (y.eval env).toNat := by
  show (if (CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [ult_apply]
  by_cases h1 : a.toNat < b.toNat <;> simp [h1] <;> omega

theorem maxS_toNat [Kraken.Labels] (env : Env) (x y : Sym) :
    ((maxS x y).eval env).toNat = max (x.eval env).toNat (y.eval env).toNat := by
  show (if (!(CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) && !(CmpOp.apply .eq .W64 (x.eval env) (y.eval env)))
    = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [ult_apply, eq_apply]
  by_cases h2 : a = b
  · subst h2; simp
  · have h3 : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : a.toNat < b.toNat <;> simp [h1, h2] <;> omega

theorem add1_apply (c : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1) := by
  simp [BinOp.apply, low, ext, BitVec.ofNat_add]

theorem mul8_toNat {c : Nat} (hc : c < 8) :
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 8)).toNat = 8 * c := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A write that misses the limb leaves the form. -/
theorem accF_skip {place : List Nat} {fb : FormRs} {k c : Nat} (h : ¬k < 2 * placedCellsRs (2 * c)) :
    accF place fb k (c + 1) = accF place fb k c := by
  rw [accF_succ]
  simp [stepF, h]

/-- A write that reaches the limb. -/
theorem accF_hit {place : List Nat} {fb : FormRs} {k c : Nat} (h : k < 2 * placedCellsRs (2 * c)) :
    accF place fb k (c + 1) = (sum1 place fb k c).add
      (FormRs.sum ((keccakPlaceLimbRs c k).map (prod (place.getD c 0) · 0))) := by
  rw [accF_succ]
  simp [stepF, h, sum1]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

theorem place_lt (h : KeccakPlacedPre rt S σ0 place fb tb m0) (c : Nat) : place.getD c 0 < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge c place.length with hc | hc
  · rw [List.getElem?_eq_getElem hc, Option.getD_some]
    exact (h.2.2.1 c hc).1
  · rw [List.getElem?_eq_none hc]; simp

theorem k_lt (h : KeccakPlacedPre rt S σ0 place fb tb m0) : kOf m0 < 26 := h.2.2.2.2.2.2.1

/-- The ghost 2 is `k`. -/
theorem g2 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 c P g st) : g 2 = BitVec.ofNat 64 (kOf m0) := by
  rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`place[i]`, as a cut loads it** from region 1. -/
theorem place_load (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Cut2} (hc : Std c = true)
    (hd : DirtyOk 384 c = true) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S σ0 tb m0 c P g st) {i : Nat} (hi : i < 8) :
    (c.envAt k g st.data).load 1 (8 * i) 8 = BitVec.ofNat 64 (place.getD i 0) := by
  have hC := ctx h hS
  have hkm := keptMine_cut hC hA hd
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hb1 : (c.envAt k g st.data).base 1 = reg m0 .rsi := by
    rw [Env.base_eq (n := 64) (show (c.regions g)[1]? = _ from region_get hc (by decide)), ← h4]
  have hl : i < place.length := by rw [h.2.1]; exact hi
  have hu : UsizeAt m0.dmem (off (reg m0 .rsi) (8 * i)) (place.getD i 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact h.2.2.1 i hl
  have hu' : UsizeAt st.data.dmem ((c.envAt k g st.data).base 1 + BitVec.ofNat 64 (8 * i)) (place.getD i 0) := by
    rw [hb1]
    refine UsizeAt.of_eq (by rw [off] at hu; exact hu) fun t ht => ?_
    rw [addr_add]
    exact hkm _ (arg_mine h hC (r := (reg m0 .rsi, 64)) (by simp) (by simp; omega))
  exact ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize hu'

/-! ## The entry -/

/-- **The entry's leaf and edge to the loop's head**: `base` moved to the frame's 40, `c = 0`. -/
theorem entry_edge (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S)
    (hA : AtP k S σ0 tb m0 entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩) {st' : MachineState}
    (hm : Match (entry.envAt k (g0 m0) m0) wE.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + cL.i)) :
    AtP k S σ0 tb m0 cL (fun g d => Held rt (σT σ0 tb) m0 384 (GL 0) (rP [(40, fb)]) [] g d ∧ XR m0 True 40 d)
      (gOf [(22, .lit 0)] (entry.envAt k (g0 m0) m0)) st' := by
  have hC := ctx h hS
  have hw := edgeOk2_within e_edge
  have hs := hm.sameOutside_within hA.wf hw
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hb0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 384, 392) := by
    rw [entry_regions]; rfl
  have hb2 : (entry.envAt k (g0 m0) m0).regions[2]? = some (reg m0 .rdx, 24) := by
    rw [entry_regions]; rfl
  -- the bytes the leaf writes: the frame's
  have hlim : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 384)] a →
      ∃ j < 392, a = rspOf m0 - BitVec.ofNat 64 384 + BitVec.ofNat 64 j := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 384) (a := a) (n := 392) (by omega)
      (by omega)
    exact ⟨i, hi, rfl⟩
  have hnb0 := tb_new h
  have hag : Agree m0.dmem st'.data.dmem (formBlocks tb) := fun a ha => hs a fun hl => by
    obtain ⟨j, hj, rfl⟩ := hlim a hl
    exact frame_not_new hC hnb0 hj ha
  have hcp : Same m0.dmem st'.data.dmem (reg m0 .rdx) (off (frB 384 m0) 40) 24 := by
    have hmap : Mapped (entry.envAt k (g0 m0) m0).mem0
        ((entry.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 0) (8 * 3) := by
      rw [Env.base_eq hb2, BitVec.add_zero]
      exact (h.2.2.2.2.2.2.2.2.1 (reg m0 .rdx, 24) (by simp)).1
    have := copy_same hm hb0 (od := 40) (by omega) e_copy hmap
    rw [Env.base_eq hb2, BitVec.add_zero] at this
    exact this
  have hrt : RtOk rt (σT σ0 tb) m0 σ0 st'.data :=
    Tables.RtOk.write (rtOk0 h) hs hk (holeKept_of_match hm hA.wf rfl) fun a ha => by
    obtain ⟨j, hj, rfl⟩ := hlim a ha
    exact ⟨frame_not_own hC (rtOk0 h) (frame_in hC hj).1 (frame_in hC hj).2, (frame_byte hC hj).2.2.2.2⟩
  have hform : FormAt st'.data.dmem (off (frB 384 m0) 40) fb tb := h.2.2.2.1.move hcp hag
  have h17 : gOf [(22, .lit 0)] (entry.envAt k (g0 m0) m0) 17 = frB 384 m0 := by
    show g0 m0 17 = _
    rw [g0, entryG_low (by decide)]
    rfl
  refine held_edge (by decide) rfl hA (σ := σ0) (d0 := m0) (L := []) (fun _ h => nomatch h)
      (blkIn_shortP (by decide) rfl)
    hm hpc e_edge e_cov (fun q hq => alignP h hS (by decide) h17 (os := [40]) (by decide) q hq)
    ⟨⟨(df_leaf hm).trans hA.p,
      rfl, nofun, σ0, ⟨[], ⟨0, 8⟩, [], ⟨⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩⟩, [tb], []⟩, hrt, ?_,
      fun x hx => (hnb0 x (by simpa [GShape.blocks, Tables.tabsBlocks] using hx)).kept hk, ?_⟩,
      fun _ => .inl (Tables.HeightsAt.move_one h.2.2.2.2.2.1 hcp)⟩
  · simpa [GShape.blocks, Tables.tabsBlocks] using live_perm h
  · refine ⟨⟨⟨rfl, fun i hi => by simp at hi⟩, rfl, fun i hi => by simp at hi⟩, fun h => by simp at h,
      fun f hf => by simp at hf, rfl, fun i hi hi' => ?_⟩
    obtain rfl : i = 0 := by simp at hi; omega
    exact ⟨hform, fun h => by simp at h⟩

/-- **From the entry to the loop's head.** -/
theorem entry_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtP k S σ0 tb m0 cL
      (fun g d => Held rt (σT σ0 tb) m0 384 (GL 0) (rP [(40, fb)]) [] g d ∧ XR m0 True 40 d) g st)
      ⟨m0, Host.addrOf k⟩ :=
  At2.walk hp (entry_at (k := k) h (ctx h hS)) (cuts := cuts) (jt := jt) wE ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, entry_edge h hS (entry_at h (ctx h hS)) hm hpc⟩, trivial⟩

/-! ## The loop's head -/

/-- The facts at the loop's head at `c`: the form after the first `c` writes at the frame's 40. -/
abbrev HL (rt : Runtime) (σ0 : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node) (m0 : MachineData)
    (c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Held rt (σT σ0 tb) m0 384 (GL c) (rP [(40, accF place fb (kOf m0) c)]) [] g d ∧ XR m0 True 40 d

/-- **The loop's head at `c`**: the return at `c = 8`, the head at `c + 1` past a write that misses the limb, or the
body. -/
theorem l_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    (hc : c ≤ 8) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cL (HL rt σ0 place fb tb m0 c) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 place fb tb m0 st' ∨
      (c < 8 ∧ ∃ g', AtP k S σ0 tb m0 cL (HL rt σ0 place fb tb m0 (c + 1)) g' st') ∨
      (c < 8 ∧ kOf m0 < 2 * placedCellsRs (2 * c) ∧ ∃ g', AtP k S σ0 tb m0 cB
        (fun g d => Held rt (σT σ0 tb) m0 384 (GL c) (rP [(40, accF place fb (kOf m0) c)]) [] g d ∧
          XR m0 True 40 d) g' st')) st := by
  have hk := k_lt h
  have h2 := g2 hA
  have h22 : g 22 = BitVec.ofNat 64 c := hA.p.1.2.1
  have h17 : g 17 = frB 384 m0 := base17 hA
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wL ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inr (.inl ?_)),
      fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have hc8 : c = 8 := kc_of (Q := fun _ c => c = 8) hcd rfl (by decide +kernel) hk (Nat.lt_succ_of_le hc) h2 h22
    subst hc8
    have hb := base_len h.2.2.2.1 h.2.2.2.2.2.1
    have hl := accF_len place fb (reg m0 .rcx).toNat 8
    exact exit_post h hS (accF_eight h.2.1 fb _) (by omega) hA hm hpc
  · obtain ⟨hc8, hnr⟩ : c < 8 ∧ ¬kOf m0 < 2 * placedCellsRs (2 * c) :=
      kc_of (Q := fun k c => c < 8 ∧ ¬k < 2 * placedCellsRs (2 * c)) hcd rfl (by decide +kernel) hk
        (Nat.lt_succ_of_le hc) h2 h22
    refine ⟨hc8, gOf [(22, .bin .add .W64 cV (.lit 1))] (cL.envAt k g st.data), ?_⟩
    have := p_move h hS (A := cL) (B := cL) (by decide) (by decide) rfl (fs := [(40, accF place fb (kOf m0) c)])
      rfl hA (blkIn_shortP (by decide) rfl) hm hpc l_skip (edgeOk2_within l_skip) (by decide) (by decide)
      (fun q hq => alignP h hS (c := cL) (by decide)
        (g := gOf [(22, .bin .add .W64 cV (.lit 1))] (cL.envAt k g st.data))
        (show gOf [(22, .bin .add .W64 cV (.lit 1))] (cL.envAt k g st.data) 17 = frB 384 m0 from h17)
        (os := [40]) (by decide) q hq) id
      (by simp [movedRe, Tables.movedOk, l_un]) (by simp) (Q := GL (c + 1)) (fun hg => by
        show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1) = _
        rw [h22, add1_apply])
    unfold HL
    rw [accF_skip hnr]
    exact this
  · obtain ⟨hc8, hr⟩ : c < 8 ∧ kOf m0 < 2 * placedCellsRs (2 * c) :=
      kc_of (Q := fun k c => c < 8 ∧ k < 2 * placedCellsRs (2 * c)) hcd rfl (by decide +kernel) hk
        (Nat.lt_succ_of_le hc) h2 h22
    refine ⟨hc8, hr, _, p_move h hS (A := cL) (B := cB) (by decide) (by decide) rfl
      (fs := [(40, accF place fb (kOf m0) c)]) rfl hA (blkIn_shortP (by decide) rfl) hm hpc l_body
      (edgeOk2_within l_body) (by decide) (by decide) (fun q hq => ?_) id (by simp [movedRe, Tables.movedOk, l_un])
      (by simp) (Q := GL c) id⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · show (g 22).toNat < 8
      rw [h22, BitVec.toNat_ofNat]
      omega
    · exact alignP h hS (c := cB) (by decide) (base17 hA) (os := [40, 72]) (by decide) q hq

/-! ## The body up to the first `add` -/

/-- **`malloc(16)`**, from `cB` to `cM1`: the accumulated form moved to the frame's 72, `f = place[c]`. -/
theorem b_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} (hc : c < 8) {F : FormRs} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtP k S σ0 tb m0 cB (fun g d => Held rt (σT σ0 tb) m0 384 (GL c) (rP [(40, F)]) [] g d ∧
      XR m0 True 40 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 cM1
      (fun g d => HMal rt (σT σ0 tb) m0 384 (GB place c) (rP [(72, F)]) [] 50 16 g d ∧ XR m0 True 72 d) g' st')
      st := by
  have h22 : g 22 = BitVec.ofNat 64 c := hA.p.1.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wB ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := b_regs
  exact p_malR (ρ := fun _ => 72) hmal hSr h (A := cB) (B := cM1) (by decide) (p := 8) (by decide) rfl rfl
    (fs := [(40, F)]) rfl hA (blkIn_shortP (by decide) rfl) hm hpc b_call (by decide) (by decide) hr1 hr2
    (by decide) (by decide) (by simp [movedRe, b_moved]) (by simp) (fun _ => rfl) fun d2 _ => by
      refine ⟨by rw [gC_gok _ _ _ _ d2 22 rfl]; exact h22, ?_⟩
      rw [gC_gok _ _ _ _ d2 23 rfl]
      show (cB.envAt k g st.data).load 1 (0 + (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [h22, mul8_toNat hc, Nat.zero_add]
      exact place_load h (by omega) (by decide) (by decide) hA hc

/-- **The key's buffer**, from `cM1` to `cN1`: a null block stops at `handle_alloc_error`; a block is region 8. -/
theorem m1_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    {F : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cM1 (fun g d => HMal rt (σT σ0 tb) m0 384 (GB place c) (rP [(72, F)]) [] 50 16 g d ∧
      XR m0 True 72 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cN1
      (fun g d => Held rt (σT σ0 tb) m0 384 (GB place c) (rP [(72, F)]) [(g 50, 16)] g d ∧ XR m0 True 72 d) g' st')
      st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  have hB := p_blk h hS (A := cM1) (B := cN1) (by decide) rfl (by decide) rfl (by decide) (by decide) hA hnz
    (blkIn_shortP (by decide) rfl) hm hpc m1_edge m1_within (by decide) (fun q hq => nomatch hq)
  exact hB.reP hB.p

/-- **The key `[min(f, k + 43), max(f, k + 43)]` and `malloc(544)`**, from `cN1` to `cM2`. -/
theorem n1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {F : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cN1 (fun g d => Held rt (σT σ0 tb) m0 384 (GB place c) (rP [(72, F)]) [(g 50, 16)] g d ∧
      XR m0 True 72 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 cM2
      (fun g d => HMal rt (σT σ0 tb) m0 384 (GK place (kOf m0) c) (rP [(72, F)]) [(g 50, 16)] 51 544 g d ∧
        XR m0 True 72 d) g' st') st := by
  have hk := k_lt h
  have h2 := g2 hA
  obtain ⟨h22, h23⟩ : GB place c g := hA.p.1.2.1
  have hf := place_lt h c
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wN1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n1_regs
  have ho : (outS.eval (cN1.envAt k g st.data)).toNat = kOf m0 + 43 := by
    show (BinOp.apply .add .W64 (g 2) (BitVec.ofNat 64 43)).toNat = _
    rw [h2]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hv : ((Sym.var 23).eval (cN1.envAt k g st.data)).toNat = place.getD c 0 := by
    show (g 23).toNat = _
    rw [h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
  exact p_mal (padF := fun g => [(g 50, 16)]) hmal hSr h (A := cN1) (B := cM2) (by decide) (p := 9) (by decide)
    rfl rfl (fs := [(72, F)]) rfl hA
    (fun _ hL => mk_blkIn8 (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc n1_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) (by simp [n1_un]) (by simp) (fun _ => rfl) (fun _ => rfl)
    fun d2 _ => by
      refine ⟨⟨by rw [gC_gok _ _ _ _ d2 22 rfl]; exact h22, by rw [gC_gok _ _ _ _ d2 23 rfl]; exact h23⟩, ?_, ?_⟩
      · rw [gC_gok _ _ _ _ d2 55 rfl]
        apply BitVec.eq_of_toNat_eq
        rw [show sv _ 55 = minS outS (.var 23) from rfl, minS_toNat, ho, hv, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.min_comm]
      · rw [gC_gok _ _ _ _ d2 56 rfl]
        apply BitVec.eq_of_toNat_eq
        rw [show sv _ 56 = maxS outS (.var 23) from rfl, maxS_toNat, ho, hv, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.max_comm]

/-- **The leaf**, from `cM2` to `cN2`: a null block stops at `handle_alloc_error`; a block is region 9. -/
theorem m2_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    {F : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cM2 (fun g d => HMal rt (σT σ0 tb) m0 384 (GK place (kOf m0) c) (rP [(72, F)])
      [(g 50, 16)] 51 544 g d ∧ XR m0 True 72 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cN2
      (fun g d => Held rt (σT σ0 tb) m0 384 (GK place (kOf m0) c) (rP [(72, F)]) [(g 50, 16), (g 51, 544)] g d ∧
        XR m0 True 72 d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  have hA' : AtP k S σ0 tb m0 cM2 (fun g' d => HMal rt (σT σ0 tb) m0 384 (GK place (kOf m0) c) (rP [(72, F)])
      [(g 50, 16)] 51 544 g' d ∧ XR m0 True 72 d) g st := hA.reP hA.p
  have hB := p_blk h hS (A := cM2) (B := cN2) (by decide) rfl (by decide) rfl (by decide) (by decide)
    (pad := [(g 50, 16)]) hA' hnz
    (mk_blkIn8 (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => by simpa using hx)
    hm hpc m2_edge m2_within (by decide) (fun q hq => nomatch hq)
  exact hB.reP hB.p

/-- **`prod(f, out(k), 0)` a record** at the frame's 136, from `cN2` to `cP1`. -/
theorem n2_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    {F : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cN2 (fun g d => Held rt (σT σ0 tb) m0 384 (GK place (kOf m0) c) (rP [(72, F)])
      [(g 50, 16), (g 51, 544)] g d ∧ XR m0 True 72 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 cP1
      (fun g d => Held rt (σT σ0 tb) m0 384 (GB place c)
        (rP [(72, F), (136, prod (place.getD c 0) (keccakOutRs + kOf m0) 0)]) [] g d ∧ XR m0 True 72 d) g' st') st := by
  have hk := k_lt h
  have hf := place_lt h c
  obtain ⟨hgb, h55, h56⟩ : GK place (kOf m0) c g := hA.p.1.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wN2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA' : AtP k S σ0 tb m0 cN2 (fun g' d => Held rt (σT σ0 tb) m0 384 (GK place (kOf m0) c) (rP [(72, F)])
      [(g 50, 16), (g 51, 544)] g' d ∧ XR m0 True 72 d) g st := hA.reP hA.p
  have := p_inline h hS (A := cN2) (B := cP1) (by decide) (p := 8) (by decide) rfl rfl (fs := [(72, F)]) rfl
    (pad := [(g 50, 16), (g 51, 544)]) (pad0 := []) hA'
    (mk_blkIn8 (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => by simpa using hx) hm hpc
    n2_edge (edgeOk2_within n2_edge) (by decide) (by decide) (by simp [n2_un]) (by simp) (od := 136) (rk := 8)
    (rl := 9) (n := 2) (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 55, .var 56]) rfl n2_inline
    n2_len (by simpa using List.Perm.swap (g 51, 544) (g 50, 16) [])
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval (cN2.envAt k g st.data)).toNat) =
      [min (place.getD c 0) (keccakOutRs + kOf m0), max (place.getD c 0) (keccakOutRs + kOf m0)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [h55, h56, BitVec.toNat_ofNat, BitVec.toNat_ofNat, outRs, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.add_comm 43]
  rw [hks, term_prod] at this
  exact this.reP ⟨⟨this.p.1.1, hgb, this.p.1.2.2⟩, this.p.2⟩

/-- **`add(acc, prod(f, out(k), 0))`**, from `cP1` to `cA1`: the sum at the frame's 40. -/
theorem p1_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cP1 (fun g d => Held rt (σT σ0 tb) m0 384 (GB place c)
      (rP [(72, accF place fb (kOf m0) c), (136, prod (place.getD c 0) (keccakOutRs + kOf m0) 0)]) [] g d ∧
        XR m0 True 72 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cA1
      (fun g d => Held rt (σT σ0 tb) m0 384 (GB place c) (rP [(40, sum1 place fb (kOf m0) c)]) [] g d ∧
        XR m0 True 40 d) g' st') st := by
  have hS : 384 ≤ S := by unfold formAddStack at hSr; omega
  obtain ⟨h22, h23⟩ : GB place c g := hA.p.1.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wP1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := p1_regs
  exact p_add hadd hSr h (A := cP1) (B := cA1) (by decide) (by decide) (p := 8) (by decide) rfl
    (accF_sorted place h.2.2.2.2.1 _ c) (sum1_ne place fb _ c) hA (blkIn_shortP (by decide) rfl) hm hpc id
    (od := 40) (by decide) (by decide) p1_call (by decide) (by decide) (by decide) hr1 hr2 hr3 hr4
    (by simp [movedRe, Tables.movedOk, p1_un.1, p1_un.2]) (by omega)
    (fun d2 q hq => alignP h hS (c := cA1) (by decide) (by rw [gC_gok [] [] [] _ d2 17 rfl]; exact base17 hA)
      (os := [40, 280])
      (by decide) q hq)
    fun d2 => ⟨by rw [gC_gok [] [] [] _ d2 22 rfl]; exact h22, by rw [gC_gok [] [] [] _ d2 23 rfl]; exact h23⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
