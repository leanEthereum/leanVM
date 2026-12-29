module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Step
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec

/-!
# A call of `counted`'s closure

`counted_call`: `side(counter)` from a cut to the next, the counter the last form record on the frame: the call takes
the counter's tree and leaves the row, a `Vec<Form>` record at the frame's `o`. `mem_counted_pre`: the closure's
precondition for `memory` and `memory_if_any`, whose prefix is `constant(SEP_MEM)` and a copy of the address on the
frame, and whose suffix is the entry's values (`MemArgs`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk)
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP hasWord usize_has live_pairwise)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

theorem HeightsAt.mono {d : DataMem} {a : BitVec 64} {n H H' : Nat} (h : HeightsAt d a n H) (hH : H ≤ H') :
    HeightsAt d a n H' := fun i hi => by
  obtain ⟨v, hv, hle⟩ := h i hi
  exact ⟨v, hv, hle.trans hH⟩

/-- The last form's tree of the records `rk` with one form more. -/
abbrev lastT (rk : GRecs) (s : GShape) : Option Node := (s.forms.drop rk.fs.length).headD none

/-- **The last form record split off** (`GAt.split`). -/
theorem gat_last {rk : GRecs} {oc : Nat} {fc : FormRs} {d : DataMem} {fr : BitVec 64} {s : GShape}
    (h : GAt { rk with fs := rk.fs ++ [(oc, fc)] } d fr s) :
    GAt rk d fr { s with forms := s.forms.take rk.fs.length } ∧ FormAt d (off fr oc) fc (lastT rk s) ∧
      (oc ∈ rk.hz → HeightsAt d (off fr oc) 1 0) ∧
      GShape.blocks { rk with fs := rk.fs ++ [(oc, fc)] } s =
        GShape.blocks rk { s with forms := s.forms.take rk.fs.length } ++ formBlocks (lastT rk s) := by
  obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := rk) (ops := [(oc, fc)]) h
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
  have h1 := hts 0 (by simp) (by rw [ht]; simp)
  have e : lastT rk s = t := by rw [lastT, ht]; rfl
  simp only [ht, List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 hbs
  rw [e]
  refine ⟨hat0, h1, fun hz => ?_, hbs⟩
  have hlen : rk.fs.length < s.forms.length := by rw [h.2.2.2.1]; simp
  have := (h.2.2.2.2 rk.fs.length (by simp) hlen).2
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at this
  exact this hz

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sc F N H : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`side(counter)`**, from a cut `A` to `B` with no block being filled: the result at the frame's `o`, the counter
`fc` the last form record, at the frame's `oc`; the caller gives the closure's precondition. The call takes the
counter's tree and leaves the row a record. -/
theorem counted_call (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr H ≤ Sc) (hC : Ctx F S [] σ0 m0)
    (hSr : Sc + F ≤ S) {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → Prop} {rk : GRecs} {o oc : Nat} {fc : FormRs} (ho' : o + 24 ≤ F + 8) (hoz : o ∉ rk.hz)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F P { rk with fs := rk.fs ++ [(oc, fc)] } []) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : ∀ L, BlkIn N A g L) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call countedClosureLabel B.i)) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim [(0, o, o + 24)] [] = true) (hwo : WriteOk N [] A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP [] (exOf [] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hun : (({ rk with fs := rk.fs ++ [(oc, fc)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : RecsIn F { rk with fs := rk.fs ++ [(oc, fc)] })
    (hrecK : ∀ q ∈ rk.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrecK2 : RecsIn F rk)
    {pp ps : BitVec 64} {pre suf : List FormRs} {tp ts : GShape → List (Option Node)}
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data →
      σ.live.Perm (s.blocks { rk with fs := rk.fs ++ [(oc, fc)] } ++ σ0.live) →
      (∀ x ∈ s.blocks { rk with fs := rk.fs ++ [(oc, fc)] }, NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt { rk with fs := rk.fs ++ [(oc, fc)] } st1.data.dmem (frB F m0) s → rspOf st1.data = frB F m0 →
      KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem → st1.data.df = false →
      CountedClosurePre rt Sc H σ pp ps pre suf (tp s) (ts s) fc (lastT rk s) st1.data)
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtF k F S σ0 m0 B
      (Held rt σ0 m0 F P { rk with vs := rk.vs ++ [(o, pre ++ fc :: suf)] } []) g' st2) st1 := by
  have hF := Held.leaf hC hA hA.p hstd (hbl _) hm (callOk2_within hok) hwo hun hrec
  have hrdi1 : reg st1.data .rdi = frB F m0 + BitVec.ofNat 64 o := (hm.regs .rdi _ hrdi).trans (hstd.ptr o)
  refine held_call (rk := rk) (r' := { rk with vs := rk.vs ++ [(o, pre ++ fc :: suf)] }) (ws := [(o, 24)])
    (padF := fun _ => []) (σs := []) (res := []) (resM := [])
    (Pc := fun σ s => CountedClosurePre rt Sc H σ pp ps pre suf (tp s) (ts s) fc (lastT rk s))
    (Qc := fun σ s => CountedClosurePost rt Sc σ pre suf fc (lastT rk s))
    (fun σ s => hcnt _ H σ _ _ _ _ _ _ _ _ hSc) hC hSr hBl hBal hA hstd hm hpc hF
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact ho') hok hcv hrsp
    (fun q hq w hw => by rw [List.mem_singleton.mp hw]; exact hrecK q hq) hrecK2
    (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun _ => rfl)
    (fun σ s h1 h2 h3 h4 h5 h6 h7 => hPc σ s h1 (by simpa using h2) (by simpa using h3) h4 h5 h6 h7)
    (fun s hat => ?_) fun d2 => by rw [hg]; exact hF.2.1
  obtain ⟨hat0, -, -, hbs⟩ := gat_last hat
  refine ⟨_, formBlocks (lastT rk s), [], hat0, ?_, hbl _, fun σ d2 hq => ?_⟩
  · rw [hbs, List.nil_append]
    exact List.perm_append_comm
  obtain ⟨σ', sh, hpost, hrow, hsw, hH, -, hno, hdf2, hhk⟩ := hq
  refine ⟨σ', sh.blocks, _, hpost, fun a ha => ?_, fun a ha hg => ?_, ⟨_, _, [], hsw, by simp, by simp⟩,
    fun b hb i hi => ?_, hdf2, hhk, fun _ hk => ?_⟩
  · rcases ha with ha | ha
    · exact .inl ⟨(o, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact ha⟩
    · exact .inr ha
  · rcases ha with ha | ha
    · exact hno a ⟨_, List.mem_singleton_self _, ha⟩
    · exact absurd ha hg
  · exact ((hH b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim)
  · rw [hrdi1] at hrow
    obtain ⟨h1, h2⟩ := hk.pushVec (o := o) hrow (fun h => absurd h hoz)
    exact ⟨_, h1, by simpa using h2⟩

/-! ## The prefix on the frame, the suffix the entry's values -/

/-- **The address and the values of `memory` and `memory_if_any`** at the entry: the address's 24 bytes at `pA`, the
three values at `pV`, their forms and heights; the trees' blocks live; all data memory off the stack, none of it the
runtime's; the values and the blocks pairwise apart. -/
structure MemArgs [Kraken.Labels] (S H : Nat) (σ0 : RtState) (pA pV : BitVec 64) (fA : FormRs) (tA : Option Node)
    (vs : Vector FormRs 3) (tv : List (Option Node)) (m0 : MachineData) : Prop where
  addr : LabOk σ0 S m0 (pA, 24)
  vals : LabOk σ0 S m0 (pV, 72)
  fA : FormAt m0.dmem pA fA tA
  hA : HeightsAt m0.dmem pA 1 H
  fV : FormSliceAt m0.dmem pV vs.toList tv
  hV : HeightsAt m0.dmem pV 3 H
  live : ∀ x ∈ formBlocks tA ++ tv.flatMap formBlocks, x ∈ σ0.live
  blk : ∀ x ∈ formBlocks tA ++ tv.flatMap formBlocks, LabOk σ0 S m0 x
  pw : ((pV, 72) :: (formBlocks tA ++ tv.flatMap formBlocks)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2

/-- The address's words, the ghosts 22 to 24. -/
def AddrG (m0 : MachineData) (pA : BitVec 64) (g : Nat → BitVec 64) : Prop :=
  g 22 = word m0.dmem (off pA 0) ∧ g 23 = word m0.dmem (off pA 8) ∧ g 24 = word m0.dmem (off pA 16)

/-- The closure `side` at the frame's `oe`: `prefix` (the frame's `op`), the values (ghost `jV`), `3`. -/
def envWr (oe op jV : Nat) : List Write :=
  [⟨0, oe, 8, .ptr 0 op⟩, ⟨0, oe + 8, 8, .var jV⟩, ⟨0, oe + 16, 8, .lit 3⟩]

/-- The address's words copied to the frame's `oa` (the ghosts 22 to 24). -/
def addrWr (oa : Nat) : List Write := [⟨0, oa, 8, .var 22⟩, ⟨0, oa + 8, 8, .var 23⟩, ⟨0, oa + 16, 8, .var 24⟩]

variable {pA pV : BitVec 64} {fA : FormRs} {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)}
  {σ : RtState} {d1 : MachineData}

/-- A byte of a region that the function only reads is as at the entry. -/
theorem lab_kept (hC : Ctx F S [] σ0 m0) (hkm : KeptMine σ0 S m0 d1) {r : BitVec 64 × Nat} (h : LabOk σ0 S m0 r)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : d1.dmem.get? p = m0.dmem.get? p := hkm _ (labOk_byte hC h hp)

/-- **The address's copy at the frame's `oa`**: from the frame's words, the entry's address's words, it holds the
address's form, its tree as at the entry, its height at most `H`. -/
theorem addr_moved (h : MemArgs S H σ0 pA pV fA tA vs tv m0) (hC : Ctx F S [] σ0 m0) (hkm : KeptMine σ0 S m0 d1)
    {oa : Nat} (hw : ∀ j < 3, UsizeAt d1.dmem (frB F m0 + BitVec.ofNat 64 (oa + 8 * j))
      (word m0.dmem (off pA (8 * j))).toNat) :
    FormAt d1.dmem (frB F m0 + BitVec.ofNat 64 oa) fA tA ∧ HeightsAt d1.dmem (frB F m0 + BitVec.ofNat 64 oa) 1 H := by
  have hb := moved_bytes (d := d1.dmem) (b := frB F m0) (o := oa) h.addr.1 fun j hj t ht => by
    have := bytes_of_usizeAt (hw j hj) t ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hs : Same m0.dmem d1.dmem pA (frB F m0 + BitVec.ofNat 64 oa) 24 := fun i hi => by
    rw [← hb i hi, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨h.fA.move hs fun a ⟨x, hx, hin⟩ => lab_kept hC hkm (h.blk x (List.mem_append_left _ hx)) hin,
    Tables.HeightsAt.move_one h.hA hs⟩

/-- **The values and their heights**, at a state whose bytes the function only reads are as at the entry. -/
theorem vals_kept (h : MemArgs S H σ0 pA pV fA tA vs tv m0) (hC : Ctx F S [] σ0 m0) (hkm : KeptMine σ0 S m0 d1) :
    FormSliceAt d1.dmem pV vs.toList tv ∧ HeightsAt d1.dmem pV vs.toList.length H := by
  obtain ⟨hl, hf⟩ := h.fV
  have h3 : vs.toList.length = 3 := Vector.length_toList
  have hsame : ∀ j n, j + n ≤ 72 → Same m0.dmem d1.dmem (off pV j) (off pV j) n := fun j n hj i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact lab_kept hC hkm h.vals (inRange_add (by show j + i < 72; omega))
  refine ⟨⟨hl, fun i hi hi' => (hf i hi hi').move (hsame (24 * i) 24 (by omega)) fun a ⟨x, hx, hin⟩ =>
    lab_kept hC hkm (h.blk x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩))) hin⟩,
    fun i hi => ?_⟩
  obtain ⟨v, hv, hvH⟩ := h.hV i (by omega)
  exact ⟨v, UsizeAt.move hv (hsame (24 * i + 8) 8 (by omega)), hvH⟩

/-- **What a `counted` reads from the frame** after a leaf from a cut that knows or wrote the closure's words and the
address's copy: the closure's three words, and the address's form after the prefix's first. -/
theorem mem_words (h : MemArgs S H σ0 pA pV fA tA vs tv m0) (hC : Ctx F S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 c P g st) (hstd : RegsOk F N σ0 S m0 c g) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {oe op jV : Nat} (hoe : oe + 24 ≤ F + 8) (hop : op + 48 ≤ F + 8)
    (hw : (envWr oe op jV ++ addrWr (op + 24)).all (hasWord c Sy) = true) (hg : AddrG m0 pA g) (hj : g jV = pV)
    (hkm : KeptMine σ0 S m0 d1) :
    (UsizeAt d1.dmem (frB F m0 + BitVec.ofNat 64 oe) (frB F m0 + BitVec.ofNat 64 op).toNat ∧
      UsizeAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 oe) 8) pV.toNat ∧
      UsizeAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 oe) 16) 3) ∧
    FormAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 op) 24) fA tA ∧
      HeightsAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 op) 24) 1 H := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hu : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ envWr oe op jV ++ addrWr (op + 24) → o + 8 ≤ F + 8 →
      UsizeAt d1.dmem (frB F m0 + BitVec.ofNat 64 o) (v.eval (c.envAt k g st.data)).toNat := fun hw' ho =>
    usize_has hA hm (List.all_eq_true.mp hw _ hw') hb0 ho
  have hoff : ∀ a b, off (frB F m0 + BitVec.ofNat 64 a) b = frB F m0 + BitVec.ofNat 64 (a + b) := fun a b => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have := hu (o := oe) (v := .ptr 0 op) (by simp [envWr]) (by omega)
    rwa [hstd.ptr op] at this
  · have := hu (o := oe + 8) (v := .var jV) (by simp [envWr]) (by omega)
    rw [hoff, ← hj]
    exact this
  · have := hu (o := oe + 16) (v := .lit 3) (by simp [envWr]) (by omega)
    rw [hoff]
    exact this
  · rw [hoff]
    obtain ⟨h22, h23, h24⟩ := hg
    refine addr_moved h hC hkm fun j hj => ?_
    match j, hj with
    | 0, _ => exact h22 ▸ hu (o := op + 24) (v := .var 22) (by simp [addrWr]) (by omega)
    | 1, _ => exact h23 ▸ hu (o := op + 24 + 8) (v := .var 23) (by simp [addrWr]) (by omega)
    | 2, _ => exact h24 ▸ hu (o := op + 24 + 16) (v := .var 24) (by simp [addrWr]) (by omega)

/-- **The closure's precondition** at a callee entered at the frame's base: the result at the frame's `o`, the closure
at `oe`, the counter at `oc`, the prefix at `op`: `constant(SEP_MEM)`, its tree `t0`, and the address's copy; the
suffix the entry's values. `t0`'s and the counter's blocks are new. -/
theorem mem_counted_pre (h : MemArgs S H σ0 pA pV fA tA vs tv m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    (h16 : (rspOf m0).toNat % 16 = 8) (hF : F % 16 = 0) (hrsp : rspOf d1 = frB F m0)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1) (hkm : KeptMine σ0 S m0 d1)
    (hdf : d1.df = false) {o oe oc op : Nat}
    (hws : ∀ w ∈ [(o, 24), (oe, 24), (oc, 24), (op, 48)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(o, 24), (oe, 24), (oc, 24), (op, 48)].Pairwise fun w w' : Nat × Nat =>
      w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB F m0 + BitVec.ofNat 64 o) (hrsi : reg d1 .rsi = frB F m0 + BitVec.ofNat 64 oe)
    (hrdx : reg d1 .rdx = frB F m0 + BitVec.ofNat 64 oc)
    (henv : UsizeAt d1.dmem (frB F m0 + BitVec.ofNat 64 oe) (frB F m0 + BitVec.ofNat 64 op).toNat ∧
      UsizeAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 oe) 8) pV.toNat ∧
      UsizeAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 oe) 16) 3)
    {H' : Nat} (hH : H ≤ H') {f0 : FormRs} {t0 tc : Option Node} {fc : FormRs}
    (hf0 : FormAt d1.dmem (frB F m0 + BitVec.ofNat 64 op) f0 t0)
    (hh0 : HeightsAt d1.dmem (frB F m0 + BitVec.ofNat 64 op) 1 H')
    (hfA : FormAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 op) 24) fA tA)
    (hhA : HeightsAt d1.dmem (off (frB F m0 + BitVec.ofNat 64 op) 24) 1 H)
    (hfc : FormAt d1.dmem (frB F m0 + BitVec.ofNat 64 oc) fc tc)
    (hfcH : HeightsAt d1.dmem (frB F m0 + BitVec.ofNat 64 oc) 1 H')
    (hN : ∀ x ∈ formBlocks t0 ++ formBlocks tc, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hNp : (formBlocks t0 ++ formBlocks tc).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    (hlive0 : ∀ x ∈ σ0.live, x ∈ σ.live) :
    CountedClosurePre rt Sr H' σ (frB F m0 + BitVec.ofNat 64 op) pV [f0, fA] vs.toList [t0, tA] tv fc tc d1 := by
  obtain ⟨h16', hret⟩ := ret_callee hC h16 hF hrt hrsp
  obtain ⟨hvals, hvH⟩ := vals_kept h hC hkm
  have h3 : vs.toList.length = 3 := Vector.length_toList
  have hNpos : ∀ x ∈ formBlocks t0 ++ formBlocks tc, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hN x hx).1, (hN x hx).2, by
      rcases List.mem_append.mp hx with hx | hx <;> exact Tables.formBlocks_pos hx⟩
  have hE : ∀ e ∈ (pV, 72) :: (formBlocks tA ++ tv.flatMap formBlocks), LabOk σ0 S m0 e ∧ 0 < e.2 := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h.vals, Nat.succ_pos 71⟩
    · refine ⟨h.blk e he, ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact Tables.formBlocks_pos he
      · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp he
        exact Tables.formBlocks_pos ht
  obtain ⟨hmapG, hno, -, -⟩ := callee_env hC hSr hrsp hrt hk0 hws hwp hNpos (Kept.refl _) hNp
  have hD := disj_mix hC hSr hrsp hrt hk0 hws hwp hNpos (Kept.refl _) hNp hE h.pw
  have hfa : frameAreas F m0 [(o, 24), (oe, 24), (oc, 24), (op, 48)] = [(reg d1 .rdi, 24), (reg d1 .rsi, 24),
      (reg d1 .rdx, 24), (frB F m0 + BitVec.ofNat 64 op, 48)] := by
    rw [hrdi, hrsi, hrdx]; rfl
  rw [hfa] at hmapG hno hD
  unfold CountedClosurePre
  refine ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, h16', hret, (hmapG _ (List.mem_cons_self ..)).1,
    by rw [hrsi]; exact henv.1, by rw [hrsi]; exact henv.2.1, by rw [hrsi, h3]; exact henv.2.2, rfl,
    ⟨rfl, fun i hi hi' => ?_⟩, hvals, by rw [hrdx]; exact hfc, Tables.HeightsAt.of_ones fun i hi => ?_,
    HeightsAt.mono hvH hH, by rw [hrdx]; exact hfcH, fun x hx => ?_, ?_, fun a ha => ?_,
    (hmapG _ (List.mem_cons_self ..)).2⟩
  · match i, hi with
    | 0, _ => simpa [off] using hf0
    | 1, _ => exact hfA
  · match i, hi with
    | 0, _ => simpa [off] using hh0
    | 1, _ => exact HeightsAt.mono hhA hH
  · -- the blocks: the records' trees, new, and the entry's, live since the entry
    have hl : x ∈ σ.live := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact (hN x (List.mem_append_left _ hx)).1
      · exact hlive0 x (h.live x (List.mem_append_left _ hx))
      · exact hlive0 x (h.live x (List.mem_append_right _ hx))
      · exact (hN x (List.mem_append_right _ hx)).1
    exact ⟨hl, (hrt.rtAt.2.1.2.2 x hl).1, (hrt.rtAt.2.1.2.2 x hl).2.1⟩
  · refine disjoint_perm hD (List.perm_iff_count.mpr fun a => ?_)
    simp only [h3, Nat.reduceMul, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.count_cons, List.count_append]
    omega
  · obtain ⟨r, hr, hin⟩ := ha
    simp only [h3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hno _ ⟨_, List.mem_cons_self .., hin⟩
    · exact hno _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hin⟩
    · exact hno _ ⟨_, by simp, hin⟩
    · exact hno _ ⟨_, by simp, hin⟩
    · exact mine_not_own hrt (labOk_byte hC h.vals hin)

/-- **A word of the address, loaded at a cut** whose region `ra` is the address and whose dirty ranges are the frame's
or born regions': as at the entry. -/
theorem addr_load (hC : Ctx F S [] σ0 m0) {n : Nat} (hO : LabOk σ0 S m0 (pA, n)) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 c P g st) (hd : DirtyOk F c = true) {ra : Nat}
    (hb : (c.regions g)[ra]? = some (pA, n)) {o : Nat} (ho : o + 8 ≤ n) :
    (c.envAt k g st.data).load ra o 8 = word m0.dmem (off pA o) := by
  have hmine : ∀ i < 8, Mine [] σ0 S m0 (pA + BitVec.ofNat 64 (o + i)) := fun i hi =>
    labOk_byte hC hO (inRange_add (by show o + i < n; omega))
  refine load_of_bytes fun i hi => ?_
  rw [Env.base_eq (env := c.envAt k g st.data) hb, BitVec.add_assoc, ← BitVec.ofNat_add]
  show st.data.dmem.get? _ = _
  rw [mine_kept hC hA hd (hmine i hi), ← get?_of_word (fun j hj => ?_) hi, off, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hmine j hj).1

/-- **`side(counter)` in `memory` and `memory_if_any`** (`counted_call` with `mem_counted_pre`): the records are
`constant(SEP_MEM)` at the frame's `op`, of height `0`, the rows `vs0` and the counter `fc` at `oc`, of a height at
most `H'`. -/
theorem mem_counted (h : MemArgs S H σ0 pA pV fA tA vs tv m0) (hcnt : CountedClosureSpec rt Sr) {H' : Nat} (hH : H ≤ H')
    (hC : Ctx F S [] σ0 m0) (hSr : countedClosureStack Sr H' + F ≤ S) (h16 : (rspOf m0).toNat % 16 = 8)
    (hF : F % 16 = 0) {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {hz : List Nat} {f0 : FormRs} {vs0 : List (Nat × List FormRs)} {o oe oc op jV : Nat} {fc : FormRs}
    (hws : ∀ w ∈ [(o, 24), (oe, 24), (oc, 24), (op, 48)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(o, 24), (oe, 24), (oc, 24), (op, 48)].Pairwise fun w w' : Nat × Nat =>
      w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1) (hoz : o ∉ hz) (hop : op ∈ hz)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F (AddrG m0 pA)
      { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)] ++ [(oc, fc)], vs := vs0 } []) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : ∀ L, BlkIn N A g L) (hd : DirtyOk F A = true) {Sy : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call countedClosureLabel B.i)) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim [(0, o, o + 24)] [] = true) (hwo : WriteOk N [] A lim = true)
    (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP [] (exOf [] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : Sy.reg .rsi = some (.ptr 0 oe)) (hrdx : Sy.reg .rdx = some (.ptr 0 oc))
    (hun : (({ ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)] ++ [(oc, fc)], vs := vs0 } :
      GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : RecsIn F { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)] ++ [(oc, fc)], vs := vs0 })
    (hrecK : ∀ q ∈ ({ ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)], vs := vs0 } : GRecs).recs,
      q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1)
    (hrecK2 : RecsIn F { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)], vs := vs0 })
    (hw : (envWr oe op jV ++ addrWr (op + 24)).all (hasWord A Sy) = true) (hj : g jV = pV)
    (hfcH : HeightsAt st1.data.dmem (frB F m0 + BitVec.ofNat 64 oc) 1 H')
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtF k F S σ0 m0 B (Held rt σ0 m0 F (AddrG m0 pA)
      { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)],
        vs := vs0 ++ [(o, [f0, fA] ++ fc :: vs.toList)] } []) g' st2) st1 := by
  have hkm := keptMine_leaf hC hA hd hm (callOk2_within hok) hlo
  have hr : ∀ (r : Reg64) (q : Nat), Sy.reg r = some (.ptr 0 q) → reg st1.data r = frB F m0 + BitVec.ofNat 64 q :=
    fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
  obtain ⟨henv, hfA, hhA⟩ := mem_words h hC hA hstd hm (hws (oe, 24) (by simp)).2.1 (hws (op, 48) (by simp)).2.1
    hw hA.p.2.1 hj hkm
  refine counted_call (rk := { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)], vs := vs0 })
    (pp := frB F m0 + BitVec.ofNat 64 op) (ps := pV) (tp := fun s => [s.forms.headD none, tA]) (ts := fun _ => tv)
    (pre := [f0, fA]) hcnt (le_refl _) hC hSr hBl hBal hBb (hws (o, 24) (by simp)).2.1 hoz hA hstd
    hbl hm hpc hok hwo hcv hrsp hrdi hun hrec hrecK hrecK2
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) hg
  have hfl : s.forms.length = 2 := hat.2.2.2.1
  obtain ⟨t0, tc, hsf⟩ : ∃ t0 tc, s.forms = [t0, tc] := by
    match hm' : s.forms, hfl with
    | [t0, tc], _ => exact ⟨t0, tc, rfl⟩
  have h0 := hat.2.2.2.2 0 (by simp) (by rw [hsf]; simp)
  have h1 := hat.2.2.2.2 1 (by simp) (by rw [hsf]; simp)
  simp only [hsf, List.singleton_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  simp only [hsf, List.headD_cons, lastT, List.length_singleton, List.drop_succ_cons, List.drop_zero]
  have hblk : formBlocks t0 ++ formBlocks tc = s.forms.flatMap formBlocks := by simp [hsf]
  have hsub : (formBlocks t0 ++ formBlocks tc).Sublist (s.blocks
      { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)] ++ [(oc, fc)], vs := vs0 }) := by
    rw [hblk]
    simp only [GShape.blocks]
    exact List.sublist_append_right _ _
  exact mem_counted_pre h hC hSr h16 hF hrsp1 hk0 hrt hkm hdf hws hwp (hr .rdi o hrdi) (hr .rsi oe hrsi)
    (hr .rdx oc hrdx) henv hH h0.1 (HeightsAt.mono (h0.2 hop) (Nat.zero_le _)) hfA hhA h1.1 hfcH
    (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub.subset hx)), hnb x (hsub.subset hx)⟩)
    ((live_pairwise hrt hperm).sublist hsub) fun x hx => hperm.mem_iff.mpr (List.mem_append_right _ hx)

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
