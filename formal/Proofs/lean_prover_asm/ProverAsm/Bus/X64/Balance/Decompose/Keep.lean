module

public import ProverAsm.Bus.X64.Balance.Decompose.Facts
public import ProverAsm.Bus.X64.Balance.Forms.Bytes
public import ProverAsm.Bus.X64.Balance.Forms.Keep

/-!
# `prove_balance`'s decomposition: the facts across a step

The facts of a side's pass (`PSide`) read the inputs, the runtime's state, the blocks handed out since the entry
(`DecStatic`'s and `DecLive`'s, the `ProverState`'s) and the blocks this part allocated (`W g ++ L`: the jobs', the
claims', the forms'). A step that writes only the entry's stack and the blocks `W g` keeps all of them but `W g`'s
bytes (`PSide.keepW`): no byte of the stack is the runtime's at the entry, so none is a block's (`blk_kept`), and
`W g` is apart from the others. In a memory that agrees on `L`, the claims, the forms and the jobs within `L` hold
(`ClaimsIn.keep`, `FormsIn.keep`, `JobsAt.keep`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Bus.X64.Balance.Forms LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

@[expose] public section

theorem E_toBytes_length (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

theorem toNat_off {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (off a k).toNat = a.toNat + k :=
  toNat_add_ofNat a k h

section
variable {L : List (BitVec 64 × Nat)} {d d' : DataMem}
  (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hag : ∀ q, InBlk L q → d'.get? q = d.get? q)
include hnw hag

/-- **Bytes within `InBlks L p n`**, `o` into it, in a memory that agrees on `L`. -/
theorem bytes_in {p a : BitVec 64} {n o : Nat} (hp : InBlks L p n) (ha : a.toNat = p.toNat + o)
    {l : List UInt8} (hl : o + l.length ≤ n) (h : BytesAt d a l) : BytesAt d' a l := by
  rcases hp with rfl | ⟨x, hx, h1, h2⟩
  · intro i hi
    omega
  · have hxw := hnw x hx
    unfold NoWrap at hxw
    intro i hi
    have hq : (a + BitVec.ofNat 64 i).toNat = p.toNat + o + i := by
      rw [toNat_add_ofNat _ _ (by omega), ha]
    rw [hag _ ⟨x, hx, by omega, by omega⟩]
    exact h i hi

/-- **A `usize` within `InBlks L p n`**. -/
theorem usize_in {p a : BitVec 64} {n o : Nat} (hp : InBlks L p n) (ha : a.toNat = p.toNat + o)
    (hl : o + 8 ≤ n) {v : Nat} (h : UsizeAt d a v) : UsizeAt d' a v :=
  ⟨h.1, bytes_in hnw hag hp ha (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hl) h.2⟩

omit hag in
/-- A range within a block does not reach the top of the address space. -/
theorem inBlks_lt {p : BitVec 64} {n : Nat} (hp : InBlks L p n) (hn : 0 < n) : p.toNat + n ≤ 2 ^ 64 := by
  rcases hp with rfl | ⟨x, hx, -, h2⟩
  · omega
  · have := hnw x hx
    unfold NoWrap at this
    omega

/-- **A `Vec`'s three words within `InBlks L p n`**. -/
theorem vec_in {p a : BitVec 64} {n o : Nat} (hp : InBlks L p n) (ha : a.toNat = p.toNat + o)
    (hl : o + 24 ≤ n) {q : BitVec 64} {len : Nat} (h : VecAt d a q len) : VecAt d' a q len := by
  have hlt := inBlks_lt hnw hp (by omega)
  obtain ⟨cap, h0, h8, h16, hr⟩ := h
  exact ⟨cap, usize_in hnw hag hp ha (by omega) h0,
    usize_in hnw hag hp (o := o + 8) (by rw [toNat_off (by omega), ha]; omega) (by omega) h8,
    usize_in hnw hag hp (o := o + 16) (by rw [toNat_off (by omega), ha]; omega) (by omega) h16, hr⟩

/-- **Scalars in `InBlks L p (24 · |xs|)`**. -/
theorem es_in {p : BitVec 64} {xs : List E} (hp : InBlks L p (24 * xs.length)) (h : EsAt d p xs) :
    EsAt d' p xs :=
  ⟨h.1, bytes_in hnw hag hp (o := 0) rfl (by rw [length_flatMap_toBytes]; omega) h.2⟩

/-- **A form** `72 t` into the forms' block `(b, 432)` of `L`. -/
theorem FormIn.keep {b : BitVec 64} (hb : (b, 432) ∈ L) {t : Nat} (ht : t < 6) {f : BusForm}
    (h : FormIn d L (off b (72 * t)) f) : FormIn d' L (off b (72 * t)) f := by
  have hbw := hnw _ hb
  unfold NoWrap at hbw
  have hB : InBlks L b 432 := .inr ⟨_, hb, le_rfl, le_rfl⟩
  have ha : (off b (72 * t)).toNat = b.toNat + 72 * t := toNat_off (by simp only at hbw; omega)
  have ha' : ∀ k, k < 72 → (off (off b (72 * t)) k).toNat = b.toNat + (72 * t + k) := fun k hk => by
    rw [toNat_off (by rw [ha]; simp only at hbw; omega), ha]; omega
  obtain ⟨⟨pc, ⟨hv, he⟩, hpc⟩, ⟨pp, hvp, ⟨hnp, hps⟩, hpp⟩, hc⟩ := h
  refine ⟨⟨pc, ⟨vec_in hnw hag hB ha (by omega) hv, es_in hnw hag (by simpa using hpc) he⟩, hpc⟩,
    ⟨pp, vec_in hnw hag hB (ha' 24 (by decide)) (by omega) hvp, ⟨hnp, fun i hi => ?_⟩, hpp⟩,
    bytes_in hnw hag hB (ha' 48 (by decide)) (by rw [E_toBytes_length]; omega) hc⟩
  have hlt := inBlks_lt hnw hpp (by omega)
  obtain ⟨h1, h2, h3⟩ := hps i hi
  refine ⟨usize_in hnw hag hpp (o := 40 * i) (toNat_off (by omega)) (by omega) h1,
    usize_in hnw hag hpp (o := 40 * i + 8) (toNat_off (by omega)) (by omega) h2,
    bytes_in hnw hag hpp (o := 40 * i + 16) (toNat_off (by omega)) (by rw [E_toBytes_length]; omega) h3⟩

/-- **A side's forms**, in a memory that agrees on `L`. -/
theorem FormsIn.keep {b : BitVec 64} {fs : Array BusForm} (h : FormsIn d L b fs) : FormsIn d' L b fs :=
  ⟨h.1, h.2.1, fun t ht => FormIn.keep hnw hag h.1 (by rw [h.2.1] at ht; exact ht) (h.2.2 t ht)⟩

/-- **A claim** within `InBlks L p n`, `o` into it. -/
theorem ClaimIn.keep {p a : BitVec 64} {n o : Nat} (hp : InBlks L p n) (ha : a.toNat = p.toNat + o)
    (hl : o + 56 ≤ n) {c : ColumnClaim} (h : ClaimIn d L a c) : ClaimIn d' L a c := by
  have hlt := inBlks_lt hnw hp (by omega)
  obtain ⟨⟨q, ⟨hv, he⟩, hq⟩, h24, h32⟩ := h
  exact ⟨⟨q, ⟨vec_in hnw hag hp ha (by omega) hv, es_in hnw hag hq he⟩, hq⟩,
    usize_in hnw hag hp (o := o + 24) (by rw [toNat_off (by omega), ha]; omega) (by omega) h24,
    bytes_in hnw hag hp (o := o + 32) (by rw [toNat_off (by omega), ha]; omega)
      (by rw [E_toBytes_length]; omega) h32⟩

/-- **The claims**, in a memory that agrees on `L`. -/
theorem ClaimsIn.keep {g : Nat → BitVec 64} {cs : List ColumnClaim} (h : ClaimsIn d L g cs) : ClaimsIn d' L g cs := by
  obtain ⟨h36, h34, hb, hc⟩ := h
  refine ⟨h36, h34, hb, fun i hi => ?_⟩
  have hlt := inBlks_lt hnw hb (by omega)
  exact ClaimIn.keep hnw hag hb (o := 56 * i) (toNat_off (by omega)) (by omega) (hc i hi)

/-- **The jobs**, in a memory that agrees on `L`, their block among `L`. -/
theorem JobsAt.keep {g : Nat → BitVec 64} {js : List (Nat × Nat)} (hj : ∀ x ∈ jobsW g, x ∈ L)
    (h : JobsAt d g js) : JobsAt d' g js := by
  obtain ⟨h83, h84, ⟨hnp, hp⟩, hb⟩ := h
  refine ⟨h83, h84, ⟨hnp, fun i hi => ?_⟩, hb⟩
  by_cases h0 : g 84 = 0
  · have : js.length ≤ 0 := by simpa [h0] using h84
    omega
  · have hB : InBlks L (g 82) (16 * (g 84).toNat) :=
      .inr ⟨(g 82, 16 * (g 84).toNat), hj _ (by simp only [jobsW, h0, ↓reduceIte, List.mem_singleton]), le_rfl,
        le_rfl⟩
    have hlt := inBlks_lt hnw hB (by omega)
    exact ⟨usize_in hnw hag hB (o := 16 * i) (toNat_off (by omega)) (by omega) (hp i hi).1,
      usize_in hnw hag hB (o := 16 * i + 8) (toNat_off (by omega)) (by omega) (hp i hi).2⟩

/-- **A finished side**, in a memory that agrees on `L`. -/
theorem SideOk.keep {b : BitVec 64} (h : SideOk d L b) : SideOk d' L b :=
  ⟨h.1, h.2.1, h.2.2.keep hnw hag le_rfl h.1⟩

end

/-- The blocks after the written ones. -/
theorem _root_.ProverAsm.Bus.X64.Balance.Forms.Blocks.right {σ0 : RtState} {m0 : MachineData} {σ : RtState}
    {d : MachineData} {W L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d (W ++ L)) : Blocks σ0 m0 σ d L :=
  ⟨(List.pairwise_append.1 hB.1).2.1, fun x hx => hB.2 x (List.mem_append_right _ hx)⟩

/-- The blocks don't wrap. -/
theorem _root_.ProverAsm.Bus.X64.Balance.Forms.Blocks.nw {σ0 : RtState} {m0 : MachineData} {σ : RtState}
    {d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L) : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx =>
  (hB.2 x hx).2.1.2.1

theorem _root_.ProverAsm.Bus.X64.Balance.Forms.InBlk.right {W L : List (BitVec 64 × Nat)} {q : BitVec 64}
    (h : InBlk L q) : InBlk (W ++ L) q :=
  h.imp fun _ hx => ⟨List.mem_append_right _ hx.1, hx.2⟩

theorem _root_.ProverAsm.Bus.X64.Balance.Forms.InBlk.left {W L : List (BitVec 64 × Nat)} {q : BitVec 64}
    (h : InBlk W q) : InBlk (W ++ L) q :=
  h.imp fun _ hx => ⟨List.mem_append_left _ hx.1, hx.2⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The blocks `L` are kept** by a step that writes only the entry's stack. -/
theorem blk_kept (h : BalancePre rt S σ0 T pool wp cell sc a m0) {σ : RtState} {d d' : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L)
    (hchg : ∀ p, d'.dmem.get? p ≠ d.dmem.get? p → scratchRet m0 S p) :
    ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
  Classical.byContradiction fun hne => by
    have hs := hchg _ hne
    exact not_src (stack_entry h hs).1 (stack_entry h hs).2 (blk_byte hB hq).1

/-- **A side's facts across a step that writes only the entry's stack and the blocks `W g`**: the inputs and the
runtime's state given after it, data memory kept, the ghosts below 81 kept, the written blocks `W' g'` the same; the
cut's own facts `Q` to `Q'` with the blocks `L` kept. No byte the step writes is one `DecStatic` reads, the
transcript's or one of `L`'s: the stack's are none of the runtime's at the entry, so none of a block's; `W g`'s are
none of `DecStatic`'s or the transcript's (`WFree`, `DecTranscript`) and apart from `L`'s (`Blocks`). -/
theorem PSide.keepW (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat}
    {W W' : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop} {g g' : Nat → BitVec 64} {d d' : MachineData} (hs : s ≤ 3) (hP : PSide rt S σ0 m0 a s W Q g d)
    (hdf : d'.df = false) (hin : InputsKept a m0 d'.dmem)
    (hrt : ∀ σ L, RtAt rt σ0 m0 σ d → Blocks σ0 m0 σ d (W g ++ L) → RtAt rt σ0 m0 σ d')
    (hk : Kept d.dmem d'.dmem)
    (hchg : ∀ p, d'.dmem.get? p ≠ d.dmem.get? p → scratchRet m0 S p ∨ InBlk (W g) p)
    (hg : ∀ j < 81, g' j = g j) (hW : W' g' = W g)
    (hQ : ∀ σ r cs L, DecStatic a σ0 m0 r.1 r.2.1 r.2.2 σ g d → Blocks σ0 m0 σ d (W g ++ L) →
      (∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) → Q r cs L g d → Q' r cs L g' d') :
    PSide rt S σ0 m0 a s W' Q' g' d' := by
  obtain ⟨-, -, hag, σ, hrt0, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', hrun,
    ⟨pv, hps, hgr, hpb, hpr⟩, hWf, L, hB, hC, hF, hO, hq⟩ := hP
  -- a byte handed out since the entry, outside `W g`, is kept
  have hsrc : ∀ q, (σ0.own q ∨ Unm m0 q) → ¬InBlk (W g) q → d'.dmem.get? q = d.dmem.get? q := fun q hq hw =>
    Classical.byContradiction fun hne => (hchg q hne).elim
      (fun hs => not_src (stack_entry h hs).1 (stack_entry h hs).2 hq) hw
  have hBL : Blocks σ0 m0 σ d L := hB.right
  have hLk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    hsrc q (blk_byte hBL hq).1 fun ⟨x, hx, hx1, hx2⟩ => by
      obtain ⟨y, hy, hy1, hy2⟩ := hq
      have := (List.pairwise_append.1 hB.1).2.2 x hx y hy
      unfold Apart at this
      omega
  have hnw := hBL.nw
  have hS' : DecStatic a σ0 m0 w beta zeta σ g d' := hS.frame (fun _ _ _ _ h _ => h) hk
    (fun _ _ _ _ _ hnb i hi => (hnb.2.2 i hi).2) fun x hx i hi => by
      rcases hS.held x hx with h0 | ⟨k, hn, -, -, -, hnew⟩
      · omega
      · exact hsrc _ (hnew i (by omega)).1 (hWf.1 x hx i hi)
  have hsame : SameOutside d.dmem d'.dmem fun p => scratchRet m0 S p ∨ InBlk (W g) p := fun p hp =>
    Classical.byContradiction fun hne => hp (hchg p hne)
  refine ⟨hdf, hin, fun k hk8 => (hg _ (by omega)).trans (hag k hk8), σ, hrt σ L hrt0 hB, hk0.trans hk, w, beta,
    zeta, sp, bytes, hM, hS'.ghosts fun j _ hj => hg j (by omega), fun j hj => ?_, fs, cs, sp', bytes', hrun,
    ⟨pv, ?_, hgr, ?_, fun p hp => ?_⟩, ⟨fun x hx i hi => ?_, fun j hj => ?_⟩, L,
    by rw [hW]; exact hB.step (fun _ h => h) hk fun x hx i hi => ((hB.2 x hx).2.1.2.2 i hi).2, ?_, fun l hl => ?_,
    fun l h1 h2 => ?_, hQ σ (w, beta, zeta) cs L hS hB hLk hq⟩
  · obtain ⟨n, hn, hlv, hnb⟩ := hL j hj
    have hj81 : j < 81 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    exact ⟨n, hn, by rw [hg j hj81]; exact hlv, by rw [hg j hj81]; exact hnb.kept hk⟩
  · rw [hg 30 (by decide)]
    exact ProverStateAt.keep hps (fun _ _ h => h) hk hsame fun p hp hR =>
      hR.elim (hpr p hp).2.1 (hpr p hp).2.2.2
  · exact hpb.imp id fun hpb b hb => ⟨(hpb b hb).1, (hpb b hb).2.kept hk⟩
  · rw [hg 30 (by decide)] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hpr p hp
    exact ⟨h1, h2, hk _ h3, by rw [hW]; exact h4⟩
  · rw [hW]
    exact hWf.1 x (by rwa [staticRegs_ghosts fun j _ hj => hg j (by omega)] at hx) i hi
  · have hj81 : j < 81 := by simp only [liveGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    rw [hW, hg j hj81]
    exact hWf.2 j hj
  · obtain ⟨h36, h34, hb, hc⟩ := ClaimsIn.keep hnw hLk hC
    exact ⟨by rw [hg 36 (by decide)]; exact h36, by rw [hg 34 (by decide)]; exact h34,
      by rw [hg 35 (by decide)]; exact hb, by rw [hg 35 (by decide)]; exact hc⟩
  · rw [hg (78 + l) (by omega)]
    exact (hF l hl).keep hnw hLk
  · rw [hg (78 + l) (by omega)]
    exact SideOk.keep hnw hLk (hO l h1 h2)

/-- **A side's facts across a step that writes only the entry's stack**: `PSide.keepW`, the blocks `W g ++ L` kept.
-/
theorem PSide.keep (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat}
    {W W' : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop} {g g' : Nat → BitVec 64} {d d' : MachineData} (hs : s ≤ 3) (hP : PSide rt S σ0 m0 a s W Q g d)
    (hdf : d'.df = false) (hin : InputsKept a m0 d'.dmem) (hrt : ∀ σ, RtAt rt σ0 m0 σ d → RtAt rt σ0 m0 σ d')
    (hk : Kept d.dmem d'.dmem) (hchg : ∀ p, d'.dmem.get? p ≠ d.dmem.get? p → scratchRet m0 S p)
    (hg : ∀ j < 81, g' j = g j) (hW : W' g' = W g)
    (hQ : ∀ σ r cs L, DecStatic a σ0 m0 r.1 r.2.1 r.2.2 σ g d → Blocks σ0 m0 σ d (W g ++ L) →
      (∀ q, InBlk (W g ++ L) q → d'.dmem.get? q = d.dmem.get? q) → Q r cs L g d → Q' r cs L g' d') :
    PSide rt S σ0 m0 a s W' Q' g' d' :=
  PSide.keepW h hs hP hdf hin (fun σ _ hr _ => hrt σ hr) hk (fun p hne => .inl (hchg p hne)) hg hW
    fun σ r cs L hDS hB _ hq => hQ σ r cs L hDS hB (blk_kept h hB hchg) hq

end

end

end ProverAsm.Bus.X64.Balance.Decompose
