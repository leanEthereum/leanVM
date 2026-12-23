module

public import ProverAsm.Commit.X64.Keep.Call
public import ProverAsm.Commit.X64.Keep.Builder
public import ProverAsm.Contract.Commit.Layout

/-!
# What the fragment holds across its steps

The values the fragment computes before its loop: the codeword's log and the lane blocks (`codeLogOf`,
`nLanesOf`) in the ghosts (`GhostN`), the builder `new` returns (`builder0`, `BuilderK`) and the table
`standard` returns (`NttKe`), each a frame slot with its heap buffers handed out along the fragment; together
(`BNK`) with the table's buffers none of the builder's, which they were handed out after.

A slot and its buffers keep their bytes across a change of memory that writes only other frame bytes, the
runtime's memory, the stack below the frame and what was not data memory (`same_on`); so the builder and the
table survive each walk and each runtime call (`BuilderKe.same`, `NttKe.same`, `BNK.same`). A walk's writes, ranges of the
frame region apart from a slot (`LimApart`), are such writes (`writes_lim`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)

@[expose] public section

section
variable [Kraken.Labels]

/-- The message's lane blocks at the start `m0`: its words over `2^(log_n - 6)`. -/
def nLanesOf (m0 : MachineData) : Nat := proveCommitLoc.msgLen m0 / 2 ^ (proveCommitLoc.logN m0 - 6)

/-- The codeword's log at the start, `log_n - 6 + log_inv_rate`. -/
def codeLogOf (m0 : MachineData) : Nat := proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0

/-- The builder `new` returns: `2^N` leaves, rows of `rowWordsOf n_lanes` words, `n_lanes` data words, 64 leaf
words. -/
def builder0 (lanes : Nat) (m0 : MachineData) : Builder :=
  Builder.new (2 ^ codeLogOf m0) (rowWordsOf (nLanesOf m0)) (nLanesOf m0) 64 lanes

/-- The ghosts from `new` on: the live-ins as at the start, the codeword's log (29), `n_lanes` (32),
`row_words` (33). -/
def GhostN (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (∀ j, 18 ≤ j → j < 29 → g j = startG m0 j) ∧ g 29 = BitVec.ofNat 64 (codeLogOf m0) ∧
    g 32 = BitVec.ofNat 64 (nLanesOf m0) ∧ g 33 = BitVec.ofNat 64 (rowWordsOf (nLanesOf m0))

/-- The builder's heap blocks: its nodes' buffer and its counters' boxes, `new`'s builder at `1344(%rsp)`. -/
abbrev builderBlocks (lanes : Nat) (m0 : MachineData) (np up : BitVec 64) (ups : List (BitVec 64)) :
    List (BitVec 64 × Nat) :=
  (builderRegions (frameAt m0 1344) np up ups none (builder0 lanes m0)).tail

/-- The table's two buffers at `ev` and `tb`. -/
abbrev tableBlocks (m0 : MachineData) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)]

/-- **The builder** of `builder0` at `1344(%rsp)`, its buffers `np`, `up`, `ups` handed out along the fragment and
pairwise apart, at `σ` in `d`. -/
abbrev BuilderKe (σ0 : RtState) (lanes : Nat) (m0 : MachineData) (np up : BitVec 64) (ups : List (BitVec 64))
    (σ : RtState) (d : MachineData) : Prop :=
  BuilderAt d.dmem (frameAt m0 1344) lanes (builder0 lanes m0) np up ups none ∧
    (∀ r ∈ builderBlocks lanes m0 np up ups, 0 < r.2 → FreshK σ0 σ m0 r d) ∧
    (builderBlocks lanes m0 np up ups).Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2)

/-- **The builder** of `builder0` at `1344(%rsp)`, its buffers handed out along the fragment, at `σ` in `d`. -/
def BuilderK (σ0 : RtState) (lanes : Nat) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  ∃ np up ups, BuilderKe σ0 lanes m0 np up ups σ d

/-- **The table** of `standard(N)` at `1712(%rsp)`, its two buffers `ev`, `tb` handed out along the fragment. -/
abbrev NttKe (σ0 : RtState) (m0 : MachineData) (ev tb : BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  NttAt d.dmem (frameAt m0 1712) ev tb (codeLogOf m0) ∧ ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d

/-- **The builder and the table** at `σ` in `d`, their buffers other blocks: `standard` hands the table's out
after `new` hands the builder's. -/
def BNK (σ0 : RtState) (lanes : Nat) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  ∃ np up ups ev tb, BuilderKe σ0 lanes m0 np up ups σ d ∧ NttKe σ0 m0 ev tb σ d ∧
    ∀ r ∈ builderBlocks lanes m0 np up ups, 0 < r.2 → r ∉ tableBlocks m0 ev tb

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A block handed out along the fragment stays one: live at a later `σ'`, data memory kept. -/
theorem FreshK.keep {σ σ' : RtState} {b : BitVec 64 × Nat} {d d' : MachineData} (h : FreshK σ0 σ m0 b d)
    (hl : b ∈ σ'.live) (hk : Kept d.dmem d'.dmem) : FreshK σ0 σ' m0 b d' :=
  ⟨hl, h.2.1, fun i hi => hk _ (h.2.2.1 i hi), h.2.2.2.1, h.2.2.2.2⟩

/-- What a change of memory from `d` may write, as `same_on` takes it: frame bytes outside the slot `o` of `n`
bytes, the runtime's memory at `σ`, the stack below the frame, what was not data memory. -/
def Writes (S : Nat) (m0 : MachineData) (o n : Nat) (σ : RtState) (d : MachineData) (a : BitVec 64) : Prop :=
  (Fragment.InFrag m0 2888 a ∧ ¬ InRange (frameAt m0 o) n a) ∨ σ.own a ∨
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) a ∨ (d.dmem.get? a).isNone

omit [Kraken.Labels] in
/-- Each range of `lim` is region 0's (the frame from `fragBase`, `fsz = 8`) and apart from the slot `o` of `n`
bytes. -/
def LimApart (o n : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 2896) && (decide (q.2.2 ≤ o + 8) || decide (o + n + 8 ≤ q.2.1))

/-- **A walk's writes apart from a slot** are frame bytes outside it. -/
theorem lim_frame (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) {o n : Nat} (hon : o + n ≤ 2888)
    {lim : List (Nat × Nat × Nat)} (hl : LimApart o n lim = true) {a : BitVec 64} (ha : InLim env lim a) :
    Fragment.InFrag m0 2888 a ∧ ¬ InRange (frameAt m0 o) n a := by
  simp only [LimApart, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨⟨hq0, hq2⟩, hq'⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hF := h.2.2.1
  have h8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  rw [Fragment.fragBase_toNat h8] at h1 h2
  refine ⟨hF.inFrag_iff.mpr ⟨by omega, show a.toNat < (rspOf m0).toNat + 2888 by omega⟩, fun hs => ?_⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hfa : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hfa]; omega), hfa] at hs
  omega

/-- **A walk's writes apart from a slot**, as `same_on` takes them. -/
theorem writes_lim (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) {o n : Nat} (hon : o + n ≤ 2888)
    {lim : List (Nat × Nat × Nat)} (hl : LimApart o n lim = true) {σ : RtState} {d : MachineData}
    {a : BitVec 64} (ha : InLim env lim a) : Writes S m0 o n σ d a :=
  .inl (lim_frame h h0 hon hl ha)

/-- **Another frame slot** `o'` of `n'` bytes, apart from the slot `o`, is frame bytes outside it. -/
theorem slot_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n o' n' : Nat}
    (hon : o + n ≤ 2888) (ho'n' : o' + n' ≤ 2888) (hap : o + n ≤ o' ∨ o' + n' ≤ o) {a : BitVec 64}
    (ha : InRange (frameAt m0 o') n' a) : Fragment.InFrag m0 2888 a ∧ ¬ InRange (frameAt m0 o) n a := by
  have hF := h.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  refine ⟨hF.inFrag_slot ho'n' ha, fun hs => ?_⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hn' : 0 < n' := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have h1 : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  have h2 : (frameAt m0 o').toNat = (rspOf m0).toNat + o' := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [h1]; omega), h1] at hs
  rw [inRange_iff (by rw [h2]; omega), h2] at ha
  omega

/-- **Another frame slot** `o'` of `n'` bytes, apart from the slot `o`, is `Writes`. -/
theorem writes_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n o' n' : Nat}
    (hon : o + n ≤ 2888) (ho'n' : o' + n' ≤ 2888) (hap : o + n ≤ o' ∨ o' + n' ≤ o) {σ : RtState}
    {d : MachineData} {a : BitVec 64} (ha : InRange (frameAt m0 o') n' a) : Writes S m0 o n σ d a :=
  .inl (slot_off h hon ho'n' hap ha)

/-- **A slot and its buffers keep their bytes**: the slot `o` of `n` bytes of the frame and blocks handed out
along the fragment, live at `σ`, across a change of memory that writes only `Writes`. -/
theorem same_on (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σ : RtState}
    {d d' : MachineData} (hrt : RtK rt σ0 T pool wp cell sc m0 σ d) (hk0 : Kept m0.dmem d.dmem) {o n : Nat}
    (hon : o + n ≤ 2888) {bufs : List (BitVec 64 × Nat)} (hb : ∀ r ∈ bufs, 0 < r.2 → FreshK σ0 σ m0 r d)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Writes S m0 o n σ d a)
    {a : BitVec 64} (ha : InRange (frameAt m0 o) n a ∨ ∃ r ∈ bufs, InRange r.1 r.2 a) :
    d'.dmem.get? a = d.dmem.get? a := by
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  refine hs a fun hw => ?_
  rcases ha with ha | ⟨r, hr, ha⟩
  · have hf := hF.inFrag_slot hon ha
    rcases hW a hw with ⟨-, hn⟩ | hw | hw | hw
    · exact hn ha
    · exact hF.not_own hstk hS (X := fun _ => False) (fun _ h => h.elim)
        (fun a h => (hrt.2.2.2.1 a h).elim .inl fun u => .inr (.inl u)) hf hw
    · exact hF.not_below hstk hf hw
    · have := hk0 _ (hF.isSome hstk hS hf)
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this
  · have hpos : 0 < r.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have hfr := hb r hr hpos
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfr.2.2.2.1 ha
    have hown := hfr.2.2.2.2 i hi
    -- a byte of the block was the runtime's or not data memory at the start
    have notMapped : ¬ (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∨ σ0.own (r.1 + BitVec.ofNat 64 i) :=
      hown.elim .inr fun u => .inl fun hs => by
        unfold Unm at u
        rw [Option.isNone_iff_eq_none.mp u] at hs
        cases hs
    rcases hW _ hw with ⟨hf, -⟩ | hw | hw | hw
    · rcases notMapped with hm | ho
      · exact hm (hF.isSome hstk hS hf)
      · exact (hF.byte hf).1 ho
    · exact hrt.2.1.1 r hfr.1 i hi hw
    · -- the stack below the frame was data memory and none of the runtime's
      have hsr : scratchRet m0 S (r.1 + BitVec.ofNat 64 i) := by
        have hsub := Fragment.sub_toNat hstk.1
        have hl := (rspOf m0).isLt
        have hS0 := hstk.1
        have h8 := hstk.2.1
        unfold scratchRet
        rw [inRange_iff (by rw [hsub]; omega), hsub] at hw
        rw [inRange_iff (by rw [hsub]; omega), hsub]
        omega
      rcases notMapped with hm | ho
      · obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange (by
          have hsub := Fragment.sub_toNat hstk.1
          have := hstk.2.1
          have := hstk.1
          unfold NoWrap; rw [hsub]; omega) hsr
        exact hm (he ▸ hstk.2.2 j hj)
      · exact h.2.2.2.1.2.2.2.1 _ hsr ho
    · have := hfr.2.2.1 i hi
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this

/-- **The builder survives a change of memory** that writes only `Writes` of its slot, the runtime keeping its
blocks live. -/
theorem BuilderKe.same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {lanes : Nat}
    {np up : BitVec 64} {ups : List (BitVec 64)}
    {σ σ' : RtState} {d d' : MachineData} (hb : BuilderKe σ0 lanes m0 np up ups σ d)
    (hrt : RtK rt σ0 T pool wp cell sc m0 σ d)
    (hk0 : Kept m0.dmem d.dmem) (hk : Kept d.dmem d'.dmem) (hl : KeepsLive σ σ') {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Writes S m0 1344 328 σ d a) :
    BuilderKe σ0 lanes m0 np up ups σ' d' := by
  obtain ⟨hB, hf, hpw⟩ := hb
  refine ⟨builderAt_agree hB hk (fun a ⟨r, hr, ha⟩ => same_on h hS hrt hk0 (by decide) hf hs hW ?_)
    (fun _ _ _ _ _ _ hv => by simp [builder0, Builder.new] at hv),
    fun r hr hn => (hf r hr hn).keep (hl _ (hf r hr hn).1) hk, hpw⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl ha
  · exact .inr ⟨r, hr, ha⟩

theorem BuilderK.same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {lanes : Nat}
    {σ σ' : RtState} {d d' : MachineData} (hb : BuilderK σ0 lanes m0 σ d) (hrt : RtK rt σ0 T pool wp cell sc m0 σ d)
    (hk0 : Kept m0.dmem d.dmem) (hk : Kept d.dmem d'.dmem) (hl : KeepsLive σ σ') {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Writes S m0 1344 328 σ d a) :
    BuilderK σ0 lanes m0 σ' d' :=
  let ⟨np, up, ups, hb⟩ := hb
  ⟨np, up, ups, hb.same h hS hrt hk0 hk hl hs hW⟩

omit [Kraken.Labels] in
/-- Words in memory that agrees on their bytes. -/
theorem ksAt_agree {d d' : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs)
    (ha : ∀ x, InRange a (8 * xs.length) x → d'.get? x = d.get? x) : KsAt d' a xs :=
  ⟨h.1, fun i hi => by
    have hi' : i < 8 * xs.length := by rwa [length_flatMap_toBytes] at hi
    rw [ha _ (inRange_add a hi' (by have := h.1; unfold NoWrap at this; omega))]
    exact h.2 i hi⟩

omit [Kraken.Labels] in
/-- **The table of `standard(dim)` in memory that agrees on its regions.** -/
theorem nttAt_agree {d d' : DataMem} {p ev tb : BitVec 64} {dim : Nat} (h : NttAt d p ev tb dim)
    (hnw : NoWrap p nttBytes) (ha : ∀ a, InRegions (nttRegions p ev tb dim) a → d'.get? a = d.get? a) :
    NttAt d' p ev tb dim := by
  have hnw' : p.toNat + 48 ≤ 2 ^ 64 := hnw
  have hb : ∀ i < 48, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi =>
    ha _ ⟨_, List.mem_cons_self, inRange_add p (n := 48) hi (by omega)⟩
  have hp : ∀ o, o + 8 ≤ 48 → ∀ {v : Nat}, UsizeAt d (off p o) v → UsizeAt d' (off p o) v :=
    fun o ho v hv => ProverAsm.Bus.X64.Coarsen.UsizeAt.of_eq hv fun i hi => by
      simp only [off]; rw [addr_add]; exact hb _ (by omega)
  have e : 8 * (nttTables dim).length = tableBytes * dim := by
    rw [length_nttTables, ← Nat.mul_assoc]
  have hev : (ev, 8 * (nttEvals dim).length) ∈ nttRegions p ev tb dim :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have htb : (tb, tableBytes * dim) ∈ nttRegions p ev tb dim :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨⟨⟨c1, u0, u8, u16, hc1⟩, hks1⟩, ⟨c2, v0, v8, v16, hc2⟩, hks2⟩ := h
  have u0' : UsizeAt d (off p 0) c1 := by simpa [off] using u0
  have v8' : UsizeAt d (off p 32) tb.toNat := by
    rw [ProverAsm.Commit.X64.Finish.off_off] at v8; exact v8
  have v16' : UsizeAt d (off p 40) dim := by
    rw [ProverAsm.Commit.X64.Finish.off_off] at v16; exact v16
  refine ⟨⟨⟨c1, by simpa [off] using hp 0 (by decide) u0', hp 8 (by decide) u8, hp 16 (by decide) u16, hc1⟩,
    ksAt_agree hks1 fun x hx => ha x ⟨_, hev, hx⟩⟩,
    ⟨c2, hp 24 (by decide) v0, ?_, ?_, hc2⟩, ksAt_agree hks2 fun x hx => ha x ⟨_, htb, e ▸ hx⟩⟩
  · rw [ProverAsm.Commit.X64.Finish.off_off]; exact hp 32 (by decide) v8'
  · rw [ProverAsm.Commit.X64.Finish.off_off]; exact hp 40 (by decide) v16'

/-- **The table at its slot survives a change of memory** that writes only `Writes` of its slot, its buffers handed
out along the fragment. -/
theorem nttAt_same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σ : RtState} {d d' : MachineData} {ev tb : BitVec 64} (hN : NttAt d.dmem (frameAt m0 1712) ev tb (codeLogOf m0))
    (hf : ∀ r ∈ [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)], 0 < r.2 →
      FreshK σ0 σ m0 r d) (hrt : RtK rt σ0 T pool wp cell sc m0 σ d)
    (hk0 : Kept m0.dmem d.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Writes S m0 1712 48 σ d a) :
    NttAt d'.dmem (frameAt m0 1712) ev tb (codeLogOf m0) := by
  have hF := h.2.2.1
  have hnw : NoWrap (frameAt m0 1712) nttBytes := by
    have : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
    show (frameAt m0 1712).toNat + 48 ≤ 2 ^ 64
    rw [show (frameAt m0 1712).toNat = (rspOf m0).toNat + 1712 from toNat_add_ofNat _ _ (by omega)]
    omega
  refine nttAt_agree hN hnw fun a ⟨r, hr, ha⟩ => same_on h hS hrt hk0 (by decide) hf hs hW ?_
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl ha
  · exact .inr ⟨r, hr, ha⟩

/-- **The table survives a change of memory** that writes only `Writes` of its slot, the runtime keeping its
blocks live. -/
theorem NttKe.same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {ev tb : BitVec 64} {σ σ' : RtState} {d d' : MachineData} (hn : NttKe σ0 m0 ev tb σ d)
    (hrt : RtK rt σ0 T pool wp cell sc m0 σ d)
    (hk0 : Kept m0.dmem d.dmem) (hk : Kept d.dmem d'.dmem) (hl : KeepsLive σ σ') {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Writes S m0 1712 48 σ d a) : NttKe σ0 m0 ev tb σ' d' :=
  ⟨nttAt_same h hS hn.1 hn.2 hrt hk0 hs hW, fun r hr hn' => (hn.2 r hr hn').keep (hl _ (hn.2 r hr hn').1) hk⟩

/-- **The builder and the table survive a change of memory** that writes only `Writes` of their slots, the
runtime keeping its blocks live. -/
theorem BNK.same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {lanes : Nat}
    {σ σ' : RtState} {d d' : MachineData} (hbn : BNK σ0 lanes m0 σ d) (hrt : RtK rt σ0 T pool wp cell sc m0 σ d)
    (hk0 : Kept m0.dmem d.dmem) (hk : Kept d.dmem d'.dmem) (hl : KeepsLive σ σ') {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW1 : ∀ a, W a → Writes S m0 1344 328 σ d a)
    (hW2 : ∀ a, W a → Writes S m0 1712 48 σ d a) : BNK σ0 lanes m0 σ' d' := by
  obtain ⟨np, up, ups, ev, tb, hb, hn, hap⟩ := hbn
  exact ⟨np, up, ups, ev, tb, hb.same h hS hrt hk0 hk hl hs hW1, hn.same h hS hrt hk0 hk hl hs hW2, hap⟩

end

end

end ProverAsm.Commit.X64.Keep
