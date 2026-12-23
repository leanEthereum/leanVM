module

public import ProverAsm.Commit.X64.Keep.Finish
public import ProverAsm.Commit.X64.Finish.Nodes

/-!
# `commit_keeping`'s root load (`cX`, `cX2` to `cY`, `cY2`)

After `finish` the tree is at `240` (`TreeK`): its nodes' buffer (ghost 57) and their count (ghost 58). `wX` panics
on a tree of no node and otherwise loads the root's address, the last node `nodes + 32 · (count − 1)` (ghost 59),
and stops at `cY` (3639), where the root's 32 bytes are region 4, born in `finish`. The region is new memory of
the cut (`root_fresh`): the nodes' block is handed out after the start's dispatches (`FreshD`), so each of its
bytes was memory the runtime could change at the start (`RtMem`) and none is a frame byte or a GOT slot's.

The cut's facts carry across the walk, which writes nothing (`px_walk`): the runtime, the table, the tree and the
codeword's buffer keep their bytes, since a frame walk writes protected bytes only.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## Memory that agrees -/

section

/-- **A cut tree's model in memory that agrees** on its 40 bytes at `p` and its nodes' bytes at `np`. -/
theorem CutTreeModelAt.agree {d d' : DataMem} {p np : BitVec 64} {t : CutTree} (h : CutTreeModelAt d p np t)
    (h1 : ∀ i < 40, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (h2 : ∀ i < 32 * (cutTreeNodes t).length, d'.get? (np + BitVec.ofNat 64 i) = d.get? (np + BitVec.ofNat 64 i)) :
    CutTreeModelAt d' p np t := by
  have hs : ∀ o, o + 8 ≤ 40 → ∀ {v : Nat}, UsizeAt d (off p o) v → UsizeAt d' (off p o) v := fun o ho v hv =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi => by
      show d'.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [addr_add]
      exact h1 _ (by omega)
  obtain ⟨⟨cap, u0, u8, u16, hle, hcap, hnz, hal⟩, ⟨hnw, hby⟩, u24, u32⟩ := h
  refine ⟨⟨cap, ProverAsm.Bus.X64.UsizeAt.of_eq u0 fun i hi => h1 i (by omega), hs 8 (by decide) u8, hs 16 (by decide) u16, hle,
    hcap, hnz, hal⟩, ⟨hnw, fun i hi => (h2 i ?_).trans (hby i hi)⟩, hs 24 (by decide) u24, hs 32 (by decide) u32⟩
  have : (List.flatMap LeanVM.Protocol.KeccakHash.digestBytes (cutTreeNodes t)).length =
      32 * (cutTreeNodes t).length := by
    simp only [List.length_flatMap, ProverAsm.Commit.X64.Finish.length_digestBytes, List.map_const',
      List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  omega

end

/-! ## The facts across a frame walk -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **The tree after `finish` in memory that agrees** on its slot at `240` and on the memory the runtime could
change at the start, which holds its nodes. -/
theorem TreeK.keep {σ : RtState} {g : Nat → BitVec 64} {d d' : MachineData} (hT : TreeK S σ0 σ T sc m0 msg g d)
    (hk : Kept d.dmem d'.dmem)
    (hag : ∀ p, (InRange (frameAt m0 240) 40 p ∨ RtMem σ0 T sc.lines m0.dmem p) →
      d'.dmem.get? p = d.dmem.get? p) : TreeK S σ0 σ T sc m0 msg g d' := by
  obtain ⟨t, hct, hN, hc, hn, h58, n, hle, ⟨hH, hl, hnew⟩⟩ := hT
  have hnw := hH.2.1
  refine ⟨t, CutTreeModelAt.agree hct (fun i hi => hag _ (.inl (inRange_add _ hi (by decide)))) fun i hi => hag _ (.inr ?_), hN,
    hc, hn, h58, n, hle, ⟨⟨fun i hi => hk _ (hH.1 i hi), hnw, hH.2.2⟩, hl, hnew⟩⟩
  rcases (hH.2.2 i (by omega)).1 with h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact h1

/-- The buffer's facts at `cX` across a change of memory that keeps the bytes of blocks handed out since the start. -/
def XKeep (σ0 : RtState) (m0 : MachineData)
    (X : Bool → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  ∀ deferred deep σ lines (d d' : MachineData), X deferred deep σ lines d → Kept d.dmem d'.dmem →
    (∀ r, FreshK σ0 σ m0 r d → ∀ p, InRange r.1 r.2 p → d'.dmem.get? p = d.dmem.get? p) →
    X deferred deep σ lines d'

/-- `PXC`'s buffer facts keep across a change of memory that keeps the bytes of blocks handed out since the start. -/
theorem xKeepC (g : Nat → BitVec 64) (hn8 : 8 * winWords m0 0 ≤ 2 ^ 64) : XKeep σ0 m0 (XC σ0 T m0 msg g) :=
  fun _ _ _ _ _ _ ⟨h38, h50, hrows, hfb, hlb, hal⟩ hk hag =>
    ⟨h38, h50, hrows.keep hn8 fun p hp => hag _ hfb p (by rw [h38]; exact hp), hfb.keep hfb.1 hk, hlb, hal⟩

end

/-! ## The root's region -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **The root's region at `cY`**, 32 bytes `32 · (len − 1)` into the nodes' block (`FreshD`, at least `32 · len`
bytes), is new memory of the cut: mapped, not wrapping, apart from the frame (the cut's other regions are
read-only), its bytes outer memory or not data memory at the start. -/
theorem root_fresh (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {B : Cut2}
    (hBrs : B.rs = rsL ++ [(59, 32)]) (hro : B.ro = [1, 2, 3, 4]) (hborn : B.born = [4]) {g' : Nat → BitVec 64}
    (h17 : g' 17 = Fragment.fragBase m0) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d d' : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hk : Kept d.dmem d'.dmem) {np : BitVec 64}
    {n len : Nat} (hfd : FreshD S σ0 σ T sc.lines m0 d np n) (hl : 32 * len ≤ n) (h1 : 0 < len)
    (h59 : g' 59 = np + BitVec.ofNat 64 (32 * (len - 1))) :
    Fresh2 m0 d' (OutK S σ0 pool wp T sc m0) B g' 4 := by
  obtain ⟨hH, hlive, -⟩ := hfd
  have hnw : NoWrap np n := hH.2.1
  have hn64 : n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  have hga : GotApart np n := hrt.1.2.2.2.1 _ hlive
  -- a byte of the root, as a byte of the nodes' block
  have byte : ∀ i < 32, g' 59 + BitVec.ofNat 64 i = np + BitVec.ofNat 64 (32 * (len - 1) + i) := fun i _ => by
    rw [h59, addr_add]
  have rtm : ∀ i < 32, RtMem σ0 T sc.lines m0.dmem (g' 59 + BitVec.ofNat 64 i) := fun i hi => by
    rw [byte i hi]
    rcases (hH.2.2 (32 * (len - 1) + i) (by omega)).1 with h2 | h2 | h2
    · exact .inl h2
    · exact .inr (.inl h2)
    · exact h2
  have ngot : ∀ i < 32, ¬ GotB (g' 59 + BitVec.ofNat 64 i) := fun i hi ⟨l, hl, hin⟩ => by
    have e : gotAddr l + BitVec.ofNat 64 (g' 59 + BitVec.ofNat 64 i - gotAddr l).toNat =
        g' 59 + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    refine hga l hl _ hin ?_
    rw [e, byte i hi]
    exact inRange_add np (by omega) hn64
  have hnw4 : NoWrap (g' 59) 32 := by
    rw [h59]
    exact NoWrap.shift hnw (by omega) (by decide)
  have hreg : ∀ r, (B.regions g')[r]? = (B.rs[r]?).map fun (q : Nat × Nat) => (g' q.1, q.2) := fun r => Cut.regions_get B.toCut g' r
  refine fresh2_new (by rw [hBrs]; rfl) (by rw [hborn]; exact List.mem_singleton_self _)
    (by rw [hreg, hBrs]; rfl) (fun i hi => by rw [byte i hi]; exact hk _ (hH.1 _ (by omega))) hnw4
    (fun r2 b2 n2 hne hr2 hro' => ?_) fun i hi => ?_
  · rw [hreg, hBrs] at hr2
    match r2, hr2 with
    | 0, hr2 =>
      cases hr2
      rw [h17]
      refine Fragment.apart_of_disjoint (by decide) (by decide) hnw4 h.2.2.1.noWrap fun p hp hf => ?_
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw4 hp
      exact (prot_frame h hS hf).not_rtMem (rtm i hi)
    | 1, _ => exact absurd hro' (by rw [hro]; decide)
    | 2, _ => exact absurd hro' (by rw [hro]; decide)
    | 3, _ => exact absurd hro' (by rw [hro]; decide)
    | 4, _ => exact absurd rfl hne
    | _ + 5, hr2 => cases hr2
  · rcases out_of h hS (ngot i hi) ((rtMem_out (rtm i hi)).elim .inl fun h2 => .inr (h2.elim .inl fun h3 =>
      .inr (.inl h3))) with h2 | h2
    · exact .inl h2
    · exact .inr (Option.isNone_iff_eq_none.mp h2)

end

/-! ## The root's load -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **`PX` across a walk** from a cut whose region 0 is the frame that writes frame slots `lim` apart from the
table's and the tree's. -/
theorem px_walk (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {k : Nat} {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    {X : Bool → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} (hX : XKeep σ0 m0 X)
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hp : PX rt S σ0 T pool wp cell sc m0 msg X g st.data) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hwr : writesWithin Sy lim = true) (hsl : InSlots lim = true) (hl1 : LimApart 1712 48 lim = true)
    (hl2 : LimApart 240 40 lim = true) : PX rt S σ0 T pool wp cell sc m0 msg X g st1.data := by
  have hF := h.2.2.1
  have h0 := Fragment.region0 hA hrs st.data
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hWL : ∀ a, InLim (A.envAt k g st.data) lim a → SlotW m0 a := fun a ha =>
    slotW_of_inLim hF.1 hF.2.1 h0 hsl ha
  have hprot : ∀ a, InLim (A.envAt k g st.data) lim a → Prot σ0 T sc m0 a := fun a ha =>
    prot_frame h hS (slotW_frag h (hWL a ha))
  obtain ⟨hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt, ⟨hN0, hft⟩, hT, hx⟩ := hp
  refine ⟨hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, dispatchRt_walk h hS hrt hk hs1 hWL,
    ⟨?_, fun r hr hn => ⟨(hft r hr hn).1.keep (hft r hr hn).1.1 hk, (hft r hr hn).2⟩⟩,
    hT.keep hk fun p hp => hs1 p fun hw => hp.elim (lim_frame h h0 (o := 240) (n := 40) (by decide) hl2 hw).2
      ((hprot p hw).not_rtMem),
    hX _ _ _ _ _ _ hx hk fun r hf p hp => hs1 p fun hw => (hprot p hw).not_fresh hf hp⟩
  exact nttAt_agree hN0 (noWrap_slot h (by decide) (by decide)) fun a ⟨r, hr, ha⟩ => hs1 a fun hw => by
    obtain ⟨hfr, hn⟩ := lim_frame h h0 (o := 1712) (n := 48) (by decide) hl1 hw
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hn ha
    · exact (prot_frame h hS hfr).not_fresh (hft r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).1 ha

/-- The root's address (ghost 59): the nodes' buffer and `32 · (count − 1)`, the count at least one. -/
def RootG (g : Nat → BitVec 64) : Prop :=
  0 < (g 58).toNat ∧ g 59 = g 57 + BitVec.ofNat 64 (32 * ((g 58).toNat - 1))

/-- **At the root's load, the codeword keeping the buffer** (`cY`): `PXC` and the root's address. -/
def PYC (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PXC rt S σ0 T pool wp cell sc m0 msg g d ∧ RootG g

/-- **At the root's load, the plan keeping nothing** (`cY2`). -/
def PY2 (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PX2 rt S σ0 T pool wp cell sc m0 msg g d ∧ RootG g

/-- The root's address `wX` computes, the count `len` at least one and `32 · len` bytes not wrapping. -/
theorem rootOff_eval {env : Env} {len : Nat} (h58 : env.vars 58 = BitVec.ofNat 64 len) (h1 : 0 < len)
    (hlt : 32 * len ≤ 2 ^ 64) :
    (Sym.bin .add .W64 (.var 57) rootOffS).eval env = env.vars 57 + BitVec.ofNat 64 (32 * (len - 1)) := by
  simp only [rootOffS, Sym.eval, BinOp.apply, low_W64, ext_W64, h58]
  congr 1
  have e1 : BitVec.ofNat 64 len - 1#64 = BitVec.ofNat 64 (len - 1) := by
    rw [show len = (len - 1) + 1 from (Nat.sub_add_cancel h1).symm, BitVec.ofNat_add, Nat.add_sub_cancel]
    exact BitVec.add_sub_cancel _ _
  have e5 : (BitVec.toNat (low Width.W8 5#64) &&& shiftMask Width.W64) = 5 := by decide
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  simp only [shiftCount, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [e5, show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (show len - 1 < 2 ^ 64 by omega), Nat.mul_comm]

/-- **`PX` under ghosts that agree below 59**, its buffer facts `X` to `X'`. -/
theorem PX.congr {X X' : Bool → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PX rt S σ0 T pool wp cell sc m0 msg X g d)
    (he : ∀ j < 59, g' j = g j) (hX : ∀ deferred deep σ lines, X deferred deep σ lines d → X' deferred deep σ lines d) :
    PX rt S σ0 T pool wp cell sc m0 msg X' g' d := by
  obtain ⟨hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt, hnl, hT, hx⟩ := h
  refine ⟨hG.of_low fun j hj => he j (by omega), ?_, ?_, deferred, deep, maxG, ?_, σ, lines, ev, tb, hrt, ?_, ?_,
    hX _ _ _ _ hx⟩
  · unfold FlagOk at *
    rw [he 38 (by decide)]
    exact hfl
  · rw [he 43 (by decide), he 38 (by decide)]
    exact v43
  · unfold PlanG at *
    simp only [he 38 (by decide), he 52 (by decide), he 53 (by decide), he 54 (by decide), he 55 (by decide),
      he 56 (by decide)]
    exact hpl
  · rw [he 42 (by decide), he 38 (by decide)]
    exact hnl
  · unfold TreeK at *
    rw [he 57 (by decide), he 58 (by decide)]
    exact hT

theorem PXC.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : PXC rt S σ0 T pool wp cell sc m0 msg g d)
    (he : ∀ j < 59, g' j = g j) : PXC rt S σ0 T pool wp cell sc m0 msg g' d :=
  PX.congr h he fun _ _ _ _ hx => by
    unfold XC at *
    rw [he 38 (by decide), he 42 (by decide), he 50 (by decide)]
    exact hx

theorem PX2.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : PX2 rt S σ0 T pool wp cell sc m0 msg g d)
    (he : ∀ j < 59, g' j = g j) : PX2 rt S σ0 T pool wp cell sc m0 msg g' d :=
  PX.congr h he fun _ _ _ _ hx => hx

/-- The ghosts after `wX`: `g`'s but the root's address 59. -/
theorem gY_low {E : Env} {j : Nat} (hj : j ≠ 59) : gOf σY E j = E.vars j := by
  have h : (j == 59) = false := by simp [hj]
  unfold gOf sv
  rw [show σY.lookup j = none by simp only [σY, List.lookup, h]]
  rfl

/-- **The root's load** from `A` (`cX`, `cX2`) to `B` (`cY`, `cY2`): the walk writes nothing; `PX` carries over and
the root's region is new memory (`root_fresh`). -/
theorem root_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {X : Bool → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} (hX : XKeep σ0 m0 X) {A B : Cut2}
    (hArs : A.rs = rsL) (hBrs : B.rs = rsL ++ [(59, 32)]) (hro : B.ro = [1, 2, 3, 4]) (hborn : B.born = [4])
    (hal : B.aliases = [(.bin .add .W64 (.var 57) rootOffS, 4, 0)]) (hbd : B.bounds = [])
    {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A
      (PX rt S σ0 T pool wp cell sc m0 msg X) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σY A B 4 Sy [] = true) (hwr : writesWithin Sy [] = true)
    (hcov : A.dirty.all (covered σY [] A B) = true) (h58 : (g 58).toNat ≠ 0)
    (hP' : PX rt S σ0 T pool wp cell sc m0 msg X g s.data → RootG (gOf σY (A.envAt k g st.data)) →
      P' (gOf σY (A.envAt k g st.data)) s.data) :
    At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) B P' (gOf σY (A.envAt k g st.data)) s := by
  have hrs : A.rs[0]? = some (17, 2888 + 8) := by rw [hArs]; rfl
  have hp := px_walk h hS hX hA hrs hA.p hm hwr (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, -, -, σ, lines, -, -, hrt, -, ⟨t, -, -, -, -, g58, n, hle, hfd⟩, -⟩ := hA.p
  have hnw : NoWrap (g 57) n := hfd.1.2.1
  have hlen : 0 < (cutTreeNodes t).length := Nat.pos_of_ne_zero fun h0 => h58 (by rw [g58, h0]; rfl)
  have hlt : 32 * (cutTreeNodes t).length ≤ 2 ^ 64 := by
    unfold NoWrap at hnw
    omega
  have h59 : gOf σY (A.envAt k g st.data) 59 =
      g 57 + BitVec.ofNat 64 (32 * ((cutTreeNodes t).length - 1)) :=
    rootOff_eval (env := A.envAt k g st.data) g58 hlen hlt
  have e57 : gOf σY (A.envAt k g st.data) 57 = g 57 := gY_low (by decide)
  have e58 : gOf σY (A.envAt k g st.data) 58 = g 58 := gY_low (by decide)
  have h58' : (g 58).toNat = (cutTreeNodes t).length := by
    rw [g58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfr := root_fresh h hS hBrs hro hborn (g' := gOf σY (A.envAt k g st.data))
    (by rw [gY_low (by decide)]; exact Fragment.base17 hA) hrt (hm.kept_ro hA.wf) hfd hle hlen h59
  refine At2.next hA hm hpc hok hfr (fun q hq => ?_) (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (A := A) (B := B)
      (l := A.dirty ++ []) (by rw [List.append_nil]; exact hcov) h)) fun h => h.elim) (hP' hp ⟨?_, ?_⟩)
  · rw [hal, List.mem_singleton] at hq
    subst hq
    show (Sym.bin .add .W64 (.var 57) rootOffS).eval (B.envAt k (gOf σY (A.envAt k g st.data)) s.data) =
      (B.envAt k (gOf σY (A.envAt k g st.data)) s.data).base 4 + BitVec.ofInt 64 0
    rw [rootOff_eval (env := B.envAt k (gOf σY (A.envAt k g st.data)) s.data) (len := (cutTreeNodes t).length)
        (by show gOf σY (A.envAt k g st.data) 58 = _; rw [e58]; exact g58) hlen hlt,
      Env.base_eq (b := gOf σY (A.envAt k g st.data) 59) (n := 32)
        (by show (B.regions (gOf σY (A.envAt k g st.data)))[4]? = _; rw [Cut.regions_get, hBrs]; rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h59, ← e57]
    rfl
  · rw [e58, h58']; exact hlen
  · rw [h59, e57, e58, h58']

/-- `wX`'s branch to the root's load: the tree has a node. -/
theorem nodes_pos {env : Env} (c : (SBool.cmp .ult .W64 (.var 58) (.lit 1)).eval env = false) :
    (env.vars 58).toNat ≠ 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at c
  exact fun h0 => by simp [BitVec.ult, h0] at c

/-- **From `cX`: the root's load**, the codeword keeping the buffer, to `cY` with `PYC`, or a stop (no node). -/
theorem cX_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX (PXC rt S σ0 T pool wp cell sc m0 msg) g st) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cY
      (PYC rt S σ0 T pool wp cell sc m0 msg) g' s) ∨ AtStop s) st := by
  obtain ⟨-, -, -, _, _, _, -, _, _, _, _, -, -, -, ⟨h38, -, -, hfb, -, -⟩⟩ := hA.p
  have hn8 : 8 * winWords m0 0 ≤ 2 ^ 64 := by
    have := hfb.2.2.2.1; rw [h38] at this; unfold NoWrap at this; omega
  have hA' : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX
      (PX rt S σ0 T pool wp cell sc m0 msg (XC σ0 T m0 msg g)) g st :=
    ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  obtain ⟨r0, -, ⟨ok, wr, cov⟩, -⟩ := wX_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wX ⟨trivial, trivial, trivial⟩
    ⟨fun s hs => (stop_leaf hp hA rfl hs.1 r0 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cX.envAt k g st.data) wX.S1 s.data := hm
  replace hpc : s.pc = Host.addrOf (k + cY.i) := hpc
  exact .done _ (.inl ⟨_, root_leaf h hS (xKeepC g hn8) rfl rfl rfl rfl rfl rfl hA' hm hpc ok wr cov
    (nodes_pos hc.1) fun hp hr => ⟨PXC.congr hp fun j hj => gY_low (by omega), hr⟩⟩)

/-- **From `cX2`: the root's load**, the plan keeping nothing, to `cY2` with `PY2`, or a stop (no node). -/
theorem cX2_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX2 (PX2 rt S σ0 T pool wp cell sc m0 msg) g st) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cY2
      (PY2 rt S σ0 T pool wp cell sc m0 msg) g' s) ∨ AtStop s) st := by
  have hA' : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX2
      (PX rt S σ0 T pool wp cell sc m0 msg fun _ _ _ _ _ => True) g st :=
    ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  obtain ⟨-, r0, -, ⟨ok, wr, cov⟩⟩ := wX_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wX2 ⟨trivial, trivial, trivial⟩
    ⟨fun s hs => (stop_leaf hp hA rfl hs.1 r0 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cX2.envAt k g st.data) wX2.S1 s.data := hm
  replace hpc : s.pc = Host.addrOf (k + cY2.i) := hpc
  exact .done _ (.inl ⟨_, root_leaf h hS (fun _ _ _ _ _ _ hx _ _ => hx) rfl rfl rfl rfl rfl rfl hA' hm hpc ok wr
    cov (nodes_pos hc.1) fun hp hr => ⟨PX2.congr hp fun j hj => gY_low (by omega), hr⟩⟩)

end

end

end ProverAsm.Commit.X64.Keep
