module

public import ProverAsm.Bus.X64.Sort.QsK.Piv

/-!
# The 16-byte quicksorts: the loop's head

`lp_step`: the limit spent, the tail call of `heapsort` on `cur`; from `64` elements the call of `median3_rec` on the
runs of `n / 8` at the candidates `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]`, back at `m3`; else the median of the
candidates the pivot, to the ancestor test (an ancestor pivot) or a partition's start, the limit decremented.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_and_self64 (x : Sym) : (Sym.bin .and .W64 x x).eval E = x.eval E := by
  show BinOp.apply .and .W64 (x.eval E) (x.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

/-- The ancestor pivot's test. -/
theorem ev_ancZ : ancZ.eval E = decide (E.vars 23 = 0) := by
  unfold ancZ
  rw [ev_eq, ev_and_self64, ev_var, ev_lit]
  rfl

/-- The limit's test, on its low 32 bits. -/
theorem ev_limZ : limZ.eval E = decide ((E.vars 22).toNat % 2 ^ 32 = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.vars 22) (E.vars 22)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h : (E.vars 22).toNat % 2 ^ 32 = 0
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_setWidth] using h
  · rw [decide_eq_false h, beq_eq_false_iff_ne, ne_eq]
    intro he
    apply h
    have := congrArg BitVec.toNat he
    simpa [BitVec.toNat_setWidth] using this

/-- The limit decremented, on its low 32 bits. -/
theorem ev_dec32 (x : Sym) (h : (x.eval E).toNat % 2 ^ 32 ≠ 0) :
    ((Sym.bin .sub .W32 x (.lit 1)).eval E).toNat = (x.eval E).toNat % 2 ^ 32 - 1 := by
  show (BinOp.apply .sub .W32 (x.eval E) (BitVec.ofNat 64 1)).toNat = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ev_dec22 {x : Sym} (hx : dec22 x = true) (h : (E.vars 22).toNat % 2 ^ 32 ≠ 0) :
    (x.eval E).toNat = (E.vars 22).toNat % 2 ^ 32 - 1 := by
  simp only [dec22, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | rfl
  · exact ev_dec32 (.var 22) h
  · rw [ev_dec32 _ (by rw [ev_trunc32]; simpa using h), ev_trunc32]
    simp

theorem ev_keep22 {x : Sym} (hx : keep22 x = true) : (x.eval E).toNat = (E.vars 22).toNat % 2 ^ 32 ∨
    x.eval E = E.vars 22 := by
  simp only [keep22, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | rfl
  · exact .inr rfl
  · exact .inl (ev_trunc32 _)

/-- A median's candidate is `v[j]`, `j` one of `0`, `4 (n / 8)`, `7 (n / 8)`. -/
theorem ev_cand {N : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 N) (hN : N < 2 ^ 59) :
    ∀ {c : Sym}, cand c = true → ∃ j, (j = 0 ∨ j = 4 * (N / 8) ∨ j = 7 * (N / 8)) ∧
      c.eval E = E.vars 20 + BitVec.ofNat 64 (16 * j)
  | .ite b x y, h => by
    simp only [cand, Bool.and_eq_true] at h
    show ∃ j, _ ∧ (if b.eval E then x.eval E else y.eval E) = _
    split
    · exact ev_cand h21 hN h.1
    · exact ev_cand h21 hN h.2
  | .var j, h => by
    simp only [cand, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · cases h; exact ⟨0, .inl rfl, by simp⟩
    · cases h
    · cases h
  | .bin op w a b, h => by
    simp only [cand, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · cases h
    · rw [h]; exact ⟨_, .inr (.inl rfl), ev_vB (v := .var 20) rfl h21 hN⟩
    · rw [h]; exact ⟨_, .inr (.inr rfl), ev_vC (v := .var 20) rfl h21 hN⟩
  | .lit _, h | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .un _ _ _, h
  | .tern _ _ _ _ _, h | .retAddr, h | .vreg _ _, h => by simp [cand, vBOf, vCOf] at h

/-- The pivot's offset: a candidate less `v`. -/
theorem ev_pivOff {N : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 N) (hN : N < 2 ^ 59) {x : Sym}
    (h : pivOff x = true) : ∃ j, (j = 0 ∨ j = 4 * (N / 8) ∨ j = 7 * (N / 8)) ∧
      x.eval E = BitVec.ofNat 64 (16 * j) := by
  match x, h with
  | .bin .sub .W64 c (.var 20), h =>
    obtain ⟨j, hj, he⟩ := ev_cand h21 hN h
    refine ⟨j, hj, ?_⟩
    show BinOp.apply .sub .W64 (c.eval E) (E.vars 20) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [he, BitVec.add_comm, BitVec.add_sub_cancel]

end

/-! ## The leaves -/

theorem limOf_lp (s : Shape) : limOf (lp s) = [(0, 0, s.F)] := by
  simp [limOf, lp, rs0]

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S S' L k N : Nat} {σ : RtState} {xs : List T}
  {m0 : MachineData} {s : Shape} {g : Nat → BitVec 64} {st : MachineState}

/-- The partition's start from a pivot `cur[i]`: `pl0` for `v[0]`, `pl1` for `v[1]`, else `plA`. -/
def posOf (i : Nat) : Nat × Int := if i = 0 then (1, 0) else if i = 1 then (1, 16) else (2, 0)

omit [Host] in
theorem posOf_ok (i : Nat) : ((posOf i).1 = 1 ∨ (posOf i).1 = 2) ∧ PosK (posOf i).1 (posOf i).2 i := by
  unfold posOf PosK
  split
  · subst_vars; simp
  · split
    · subst_vars; simp
    · refine ⟨.inr rfl, .inl ⟨rfl, rfl, by omega⟩⟩

/-- Where the pivot's choice goes: the ancestor test or a partition's start, ghost 21 (the elements' count) `n`. -/
def PivNext (s : Shape) (Le : T → T → Prop) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) (k : Nat) (n : BitVec 64) (st : MachineState) : Prop :=
  (∃ born g, AtK s k S σ xs m0 (anC s born) (PAn PairAt 16 Le rt S L σ xs m0 born) g st ∧ g 21 = n) ∨
    (∃ i g, AtK s k S σ xs m0 (pc s s.iPl (posOf i).1 (posOf i).2)
      (Piv PairAt 16 Le rt S L σ xs m0 (fun _ _ j => PosK (posOf i).1 (posOf i).2 j)) g st ∧ g 21 = n)

/-- Where a step of the loop goes: the function's end or a stop; `m3`; the ancestor test; a partition's start; ghost
21 `n`. -/
def LpNext (s : Shape) (Le : T → T → Prop) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) (k : Nat) (n : BitVec 64) (st : MachineState) : Prop :=
  DoneP PairAt 16 Le rt S σ xs m0 st ∨
    (∃ g, AtK s k S σ xs m0 (m3 s) (PM3 PairAt 16 Le rt S L σ xs m0) g st ∧ g 21 = n) ∨
    PivNext s Le rt S L σ xs m0 k n st

omit [Host] in
theorem edgeP_parts [Kraken.Labels] {A B : Cut2} {piv : Sym → Bool} {lf : Leaf} (h : edgeP A B piv lf = true) :
    edgeOk2 (σOf B lf.S) A B 1 lf.S (limOf A) = true ∧ σPiv (σOf B lf.S) piv = true ∧ al29 B (σOf B lf.S) = true := by
  simp only [edgeP, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

omit [Host] in
theorem σPiv_parts {σ' : List (Nat × Sym)} {piv : Sym → Bool} (h : σPiv σ' piv = true) :
    sv σ' 20 = .var 20 ∧ sv σ' 21 = .var 21 ∧ dec22 (sv σ' 22) = true ∧ sv σ' 23 = .var 23 ∧ piv (sv σ' 24) = true := by
  simp only [σPiv, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

omit [Host] in
theorem gC28_other [Kraken.Labels] {σ' : List (Nat × Sym)} {E : Env} {d : MachineData} {j : Nat} (hj : j ≠ 28) :
    gC σ' [(.rax, 28)] [] E d j = (sv σ' j).eval E := by
  have h : (28 == j) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [gC, List.find?, h]

omit [Host] in
theorem gC28 [Kraken.Labels] {σ' : List (Nat × Sym)} {E : Env} {d : MachineData} :
    gC σ' [(.rax, 28)] [] E d 28 = d.regs.get64 .rax := by
  simp [gC, List.find?]

/-- **The pivot chosen**, at a leaf of a cut `A` writing only the frame into `B`, whose ghosts keep `v`, `n`, the
ancestor pivot, decrement the limit and give the pivot's offset `16 j`. -/
theorem piv_of (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtK s k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, s.F + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) {st' : MachineState} {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σOf B Sy) A B 1 Sy lim = true) (hfr : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ s.F)
    (hσ : σPiv (σOf B Sy) (fun _ => true) = true) (hdf : st.data.df = false) {σc : RtState} {pre cur : List T}
    (hrt : RtNow 16 rt S σ xs m0 σc st.data) (hloop : Loop PairAt 16 Le xs m0 g st.data pre cur)
    (h33 : 33 ≤ (g 21).toNat) (hL1 : (g 22).toNat < 2 ^ 32) (hL2 : (g 22).toNat ≤ L) (hz : 0 < (g 22).toNat)
    {j : Nat} (hj : j < cur.length) (ej : (sv (σOf B Sy) 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 (16 * j))
    {Q : List T → List T → Nat → Prop} (hQ : Q pre cur j) :
    Piv PairAt 16 Le rt S L σ xs m0 Q (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data := by
  obtain ⟨hv, hperm, hdone, e20, e21, hanc⟩ := hloop
  obtain ⟨t20, t21, t22, t23, -⟩ := σPiv_parts hσ
  have hlen' : (pre ++ cur).length = xs.length := hperm.length_eq
  have hw' := ww_of_edgeOk2 hok
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' fun q hq => .inl (hfr q hq)
  have hv' := leaf_keep pairAt_local hpre hS hA hA0 hm hw' hfr hlen' hv
  have hlz' : (g 22).toNat % 2 ^ 32 ≠ 0 := by rw [Nat.mod_eq_of_lt hL1]; omega
  refine ⟨(Coarsen.df_leaf hm).trans hdf, ?_, ⟨by omega, ?_⟩, σc, pre, cur, j, hrtf hrt,
    ⟨hv', hperm, hdone, ?_, ?_, ?_⟩, hj, ej, hQ⟩
  · show 33 ≤ ((sv _ 21).eval _).toNat
    rw [t21]; exact h33
  · show ((sv _ 22).eval _).toNat < 2 ^ 32 ∧ ((sv _ 22).eval _).toNat ≤ L - 1
    rw [ev_dec22 t22 hlz']
    change (g 22).toNat % 2 ^ 32 - 1 < _ ∧ (g 22).toNat % 2 ^ 32 - 1 ≤ L - 1
    omega
  · show (sv _ 20).eval _ = _
    rw [t20]; exact e20
  · show (sv _ 21).eval _ = _
    rw [t21]; exact e21
  · show AncOk PairAt 16 Le m0 ((sv _ 23).eval _) pre cur
    rw [t23]; exact hanc

omit [Host] in
theorem σPiv_weak {σ' : List (Nat × Sym)} {piv : Sym → Bool} (h : σPiv σ' piv = true) : σPiv σ' (fun _ => true) = true := by
  simp only [σPiv, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, trivial⟩

/-- **A leaf into the ancestor test** after the pivot's choice: the ancestor pivot not none, the edges into `an` and
`anB`, each giving the pivot's offset `16 j` of an element. -/
theorem an_next (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtK s k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, s.F + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) (hfr : ∀ q ∈ limOf A, q.1 = 0 ∧ q.2.2 ≤ s.F) {lf : Leaf}
    {st' : MachineState} (hm : Match (A.envAt k g st.data) lf.S st'.data) (hdf : st.data.df = false)
    {σc : RtState} {pre cur : List T} (hrt : RtNow 16 rt S σ xs m0 σc st.data)
    (hloop : Loop PairAt 16 Le xs m0 g st.data pre cur) (h33 : 33 ≤ (g 21).toNat) (hL1 : (g 22).toNat < 2 ^ 32)
    (hL2 : (g 22).toNat ≤ L) (hz : 0 < (g 22).toNat) {piv : Sym → Bool}
    (hpc : st'.pc = Host.addrOf (k + s.iAn)) (hea : edgeP A (an s) piv lf = true)
    (heb : edgeP A (anB s) piv lf = true) (h23 : g 23 ≠ 0)
    (hj : ∀ B, edgeP A B piv lf = true →
      ∃ j < cur.length, (sv (σOf B lf.S) 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 (16 * j)) :
    ∃ born g', AtK s k S σ xs m0 (anC s born) (PAn PairAt 16 Le rt S L σ xs m0 born) g' st' ∧ g' 21 = g 21 := by
  have hl0 : LimOk 16 s.F xs m0 A g (limOf A) := fun q hq => .inl (hfr q hq)
  have go : ∀ born, edgeP A (anC s born) piv lf = true → (born = true ↔ pre ≠ []) →
      ∃ born g', AtK s k S σ xs m0 (anC s born) (PAn PairAt 16 Le rt S L σ xs m0 born) g' st' ∧ g' 21 = g 21 := by
    intro born he hb
    obtain ⟨hok, hσ, h29⟩ := edgeP_parts he
    obtain ⟨-, t21, -, t23, -⟩ := σPiv_parts hσ
    obtain ⟨j, hjl, ej⟩ := hj _ he
    refine ⟨born, _, to_an hs hpre hS hA hA0 hAd hm hpc hok hl0 h29
      (piv_of hpre hS hA hA0 hAd hm hok hfr (σPiv_weak hσ) hdf hrt hloop h33 hL1 hL2 hz hjl ej ⟨?_, hb⟩), ?_⟩
    · show (sv _ 23).eval _ ≠ 0
      rw [t23]; exact h23
    · show (sv _ 21).eval _ = _
      rw [t21]; rfl
  by_cases hpre0 : pre = []
  · exact go false hea (by simp [hpre0])
  · exact go true heb (by simp [hpre0])

/-- **A leaf into a partition's start** after the pivot's choice `cur[j]`: the edge into its start for `posOf j`. -/
theorem pl_next (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtK s k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, s.F + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) (hfr : ∀ q ∈ limOf A, q.1 = 0 ∧ q.2.2 ≤ s.F) {lf : Leaf}
    {st' : MachineState} (hm : Match (A.envAt k g st.data) lf.S st'.data) (hdf : st.data.df = false)
    {σc : RtState} {pre cur : List T} (hrt : RtNow 16 rt S σ xs m0 σc st.data)
    (hloop : Loop PairAt 16 Le xs m0 g st.data pre cur) (h33 : 33 ≤ (g 21).toNat) (hL1 : (g 22).toNat < 2 ^ 32)
    (hL2 : (g 22).toNat ≤ L) (hz : 0 < (g 22).toNat) {piv : Sym → Bool} {j : Nat} (hjl : j < cur.length)
    (hpc : st'.pc = Host.addrOf (k + s.iPl)) (he : edgeP A (pc s s.iPl (posOf j).1 (posOf j).2) piv lf = true)
    (ej : (sv (σOf (pc s s.iPl (posOf j).1 (posOf j).2) lf.S) 24).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 (16 * j)) :
    ∃ i g', AtK s k S σ xs m0 (pc s s.iPl (posOf i).1 (posOf i).2)
      (Piv PairAt 16 Le rt S L σ xs m0 (fun _ _ j => PosK (posOf i).1 (posOf i).2 j)) g' st' ∧ g' 21 = g 21 := by
  obtain ⟨hok, hσ, h29⟩ := edgeP_parts he
  obtain ⟨-, t21, -⟩ := σPiv_parts hσ
  exact ⟨j, _, to_pc hs hpre hS hA hA0 hAd hm (posOf_ok j).1 hpc hok (fun q hq => .inl (hfr q hq)) h29
    (fun _ _ _ h => h) (piv_of hpre hS hA hA0 hAd hm hok hfr (σPiv_weak hσ) hdf hrt hloop h33 hL1 hL2 hz hjl ej
      (posOf_ok j).2), by show (sv _ 21).eval _ = _; rw [t21]; rfl⟩

/-- **The loop's head**: the limit spent, `heapsort`'s tail call; from `64` elements, `median3_rec`; else the pivot
the median of the candidates, to the ancestor test or a partition's start. -/
theorem lp_step (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS' : S' + s.F ≤ S)
    (hp : Placed C.code k) {n0 n1 : Nat} (hn0 : n0 ≤ 33) (hn1 : xs.length ≤ n1)
    (hheap : UnstableSpec C.lH rt S PairAt 16 n0 n1 C.Le)
    (hm3 : Median3Spec C.lM rt S' PairAt 16)
    (hA : AtK s k S σ xs m0 (lp s) (PLp PairAt 16 C.Le rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (LpNext s C.Le rt S L σ xs m0 k (g 21)) st := by
  have hS : s.F ≤ S := by omega
  obtain ⟨hdf, h33, ⟨hL1, hL2⟩, σc, pre, cur, hrt, hv, hperm, hdone, e20, e21, hanc⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wLp
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen' : (pre ++ cur).length = xs.length := hperm.length_eq
  have hlen : pre.length + cur.length = xs.length := by simpa using hlen'
  have hN : cur.length < 2 ^ 59 := by omega
  have hc33 : 33 ≤ cur.length := by
    rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  obtain ⟨e25, e26⟩ := lp_cand hA e21 hN
  have hA0 : (lp s).rs[0]? = some (17, s.F + 8) := rfl
  have hAd : ∀ q ∈ (lp s).dirty, q = (0, 0, s.F) := fun q h => List.mem_singleton.mp h
  have hfr : ∀ q ∈ limOf (lp s), q.1 = 0 ∧ q.2.2 ≤ s.F := fun q hq => by
    rw [limOf_lp, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
  have hl0 : LimOk 16 s.F xs m0 (lp s) g (limOf (lp s)) := fun q hq => .inl (hfr q hq)
  have hregs := lp_regOk (s := s) hpre hlen' hc33 e20 (by rw [e25, e20]) (by rw [e26, e20])
  have hcur : ∀ {d : MachineData}, ElemsAt PairAt 16 d.dmem (reg m0 .rdi) (pre ++ cur) →
      ElemsAt PairAt 16 d.dmem (g 20) cur := fun h => by rw [e20]; exact (ElemsAt.append.mp h).2
  set E := (lp s).envAt k g st.data with hE
  have v21 : E.vars 21 = BitVec.ofNat 64 cur.length := e21
  have hq8 : 4 ≤ cur.length / 8 := by omega
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold lpOk at h
    cases hst : lf.stop with
    | call l i =>
      rw [hst] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      show _ = _
      rw [h.1.1.1.1.1.1.1.1.1.2]
      rfl
    | _ => first | trivial | (rw [hst] at h; exact absurd h (by simp))
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold lpOk at h
  cases hst : lf.stop with
  | out l =>
    -- `heapsort`
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, htail⟩, hrdi⟩, hrsi⟩ := h
    subst hl
    have hw' := ww_of_tailOk htail
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' hl0
    have hv' := leaf_keep pairAt_local hpre hS hA hA0 hm hw' hfr hlen' hv
    exact Eventually.mono (tail_sort pairAt_local pairAt_mapped (by decide) hheap hpre hA hm hpc htail (hrtf hrt) hv'
      hperm hdone ((hm.regs .rdi _ hrdi).trans e20) ((hm.regs .rsi _ hrsi).trans e21) (by omega) (by omega)
      ((Coarsen.df_leaf hm).trans hdf)) fun _ h => .inl h
  | call l i =>
    -- `median3_rec`
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hi⟩, hlz⟩, hok⟩, hσ⟩, hk22⟩, rsp⟩, rdi⟩, rsi⟩, rdx⟩, rcx⟩ := h
    subst hl hi
    have hw' := ww_of_callOk2 hok
    obtain ⟨-, hk1, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' hl0
    have hv' := leaf_keep pairAt_local hpre hS hA hA0 hm hw' hfr hlen' hv
    have hk01 : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans hk1
    obtain ⟨t17, t17n, -⟩ := frame_bounds hpre hS hA
    have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
    have b17 := base_fr hA
    have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 s.F := by
      rw [show rspOf st'.data = _ from hm.regs .rsp _ rsp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show E.regions[0]? = some (g 17, s.F + 8) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero, b17]
    have hrt1 := hrtf hrt
    have hreg := hrt1.region hpre hrsp hS' (j := pre.length) (n := cur.length) (by omega)
    have hq : (reg st'.data .rcx).toNat = cur.length / 8 := by
      rw [show reg st'.data .rcx = _ from hm.regs .rcx _ rcx, ev_q8 (n := .var 21) v21 (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hPc : Median3Pre rt S' σc PairAt 16 cur (g 20) st'.data := by
      refine ⟨hrt1.rtPre hpre hk01 hrsp hS', hcur hv', by rw [hq]; omega, fun p hp => ?_, by
        rw [e20, off, toNat_add_ofNat _ _ (by omega)]; omega, ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩,
        (Coarsen.df_leaf hm).trans hdf⟩
      · rw [hq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by omega, by rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdi]; simp [off]⟩
        · refine ⟨4 * (cur.length / 8), by omega, ?_⟩
          rw [show reg st'.data .rsi = _ from hm.regs .rsi _ rsi, ev_vB (v := .var 20) (n := .var 21) rfl v21 hN]; rfl
        · refine ⟨7 * (cur.length / 8), by omega, ?_⟩
          rw [show reg st'.data .rdx = _ from hm.regs .rdx _ rdx, ev_vC (v := .var 20) (n := .var 21) rfl v21 hN]; rfl
      · rw [List.mem_singleton] at hr
        subst hr
        rw [e20]
        exact ⟨hreg.1, fun i hi => hreg.2.1 i hi, hreg.2.2⟩
    have hb0 : ∀ env : Env, env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 s.F, s.F + 8) →
        ∀ q ∈ (m3 s).bounds, (q.1.eval env).toNat < q.2 := fun env h0 =>
      bd0_ok h0 (by rw [← b17]; have := hs.align; have := hs.copy; have := pre_align hpre.1.1; omega)
        (by rw [← b17]; omega) hs.copy
    refine Eventually.mono (call_at (B := m3 s) (P' := fun g' d => PM3 PairAt 16 C.Le rt S L σ xs m0 g' d ∧ g' 21 = g 21)
      hpre hS hS' hA hA0 hAd hregs hrt rfl rfl hb0 rfl hm hrsp hpc
      (hm3 σc cur (g 20)) hPc rfl hok hl0 (G := fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ _ _ _ (h : False) => h.elim)
      (fun a ⟨q, hq, _⟩ => nomatch hq) (fun d2 ⟨hpost, _, hdf2⟩ => ⟨σc, hpost, rfl, fun _ h => h.elim, hdf2⟩)
      (fun d2 σc' hq2 hrt2 hpost hdf2 => ?_)) fun st2 h => ?_
    · obtain ⟨-, ⟨i, hi, hrax⟩, -⟩ := hq2
      obtain ⟨t20, t21, -, t23⟩ := σHas_eq hσ
      have g20 : gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] E d2 20 = g 20 := by
        rw [gC28_other (by decide), t20]; rfl
      have g21 : gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] E d2 21 = g 21 := by
        rw [gC28_other (by decide), t21]; rfl
      have g23 : gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] E d2 23 = g 23 := by
        rw [gC28_other (by decide), t23]; rfl
      have g22 : (gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] E d2 22).toNat = (g 22).toNat := by
        rw [gC28_other (by decide)]
        rcases ev_keep22 (E := E) hk22 with h | h
        · rw [h]; exact Nat.mod_eq_of_lt hL1
        · rw [h]; rfl
      have hvd2 : ElemsAt PairAt 16 d2.dmem (reg m0 .rdi) (pre ++ cur) :=
        ElemsAt.of_eq pairAt_local hv' fun t ht => hrt1.keep hpre hrsp hS' hk01 hpost (by
          unfold Sl
          rw [hlen'] at ht
          rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
          omega) id
      have hz : 0 < (g 22).toNat := by
        have := condB_eval hc hlz
        rw [ev_limZ] at this
        have h' : ¬(g 22).toNat % 2 ^ 32 = 0 := of_decide_eq_false this
        rw [Nat.mod_eq_of_lt hL1] at h'
        omega
      refine ⟨⟨⟨hdf2, ?_, ?_, σc', pre, cur, hrt2, hvd2, hperm, hdone, ?_, ?_, ?_⟩, by rw [g22]; exact hz, i, ?_, ?_⟩,
        g21⟩
      · rw [g21]; exact h33
      · show (gC _ _ _ E d2 22).toNat < _ ∧ (gC _ _ _ E d2 22).toNat ≤ L
        rw [g22]; exact ⟨hL1, hL2⟩
      · rw [g20]; exact e20
      · rw [g21]; exact e21
      · rw [g23]; exact hanc
      · rw [g21, e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
      · rw [gC28, g20]; exact hrax
    · rcases h with ⟨g', h⟩ | h
      · exact .inr (.inl ⟨g', AtQ.withP h h.p.1, h.p.2⟩)
      · exact .inl (.inr h)
  | «at» i =>
    -- to the ancestor test or a partition
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hlz, hbr⟩ := h
    have hlz' : (g 22).toNat % 2 ^ 32 ≠ 0 := by
      have := condB_eval hc hlz
      rw [ev_limZ] at this
      exact of_decide_eq_false this
    have hz : 0 < (g 22).toNat := by rw [Nat.mod_eq_of_lt hL1] at hlz'; omega
    have hloop : Loop PairAt 16 C.Le xs m0 g st.data pre cur := ⟨hv, hperm, hdone, e20, e21, hanc⟩
    have hj : ∀ B, edgeP (lp s) B pivOff lf = true →
        ∃ j < cur.length, (sv (σOf B lf.S) 24).eval E = BitVec.ofNat 64 (16 * j) := fun B he => by
      obtain ⟨j, hj, ej⟩ := ev_pivOff (E := E) (N := cur.length) v21 hN (σPiv_parts (edgeP_parts he).2.1).2.2.2.2
      exact ⟨j, by omega, ej⟩
    rcases hbr with ⟨⟨⟨hi, haz⟩, hea⟩, heb⟩ | ⟨⟨⟨hi, hp0⟩, hpA⟩, h24⟩
    · subst hi
      have h23 : g 23 ≠ 0 := by
        have := condB_eval hc haz
        rw [ev_ancZ] at this
        exact of_decide_eq_false this
      exact .done _ (.inr (.inr (.inl (an_next hs hpre hS hA hA0 hAd hfr hm hdf hrt hloop h33 hL1 hL2 hz hpc hea heb
        h23 hj))))
    · subst hi
      obtain ⟨j, hj, ej⟩ := ev_pivOff (E := E) (N := cur.length) v21 hN (σPiv_parts (edgeP_parts hp0).2.1).2.2.2.2
      have hjl : j < cur.length := by omega
      rcases hj with rfl | hj
      · exact .done _ (.inr (.inr (.inr (pl_next hs hpre hS hA hA0 hAd hfr hm hdf hrt hloop h33 hL1 hL2 hz hjl hpc
          hp0 ej))))
      · have hpos : posOf j = (2, 0) := by simp only [posOf]; split <;> [omega; split <;> [omega; rfl]]
        have hpA' : edgeP (lp s) (pc s s.iPl (posOf j).1 (posOf j).2) pivOff lf = true := by rw [hpos]; exact hpA
        refine .done _ (.inr (.inr (.inr (pl_next hs hpre hS hA hA0 hAd hfr hm hdf hrt hloop h33 hL1 hL2 hz hjl hpc
          hpA' ?_))))
        rw [hpos]
        show (sv (σOf (plA s) lf.S) 24).eval E = _
        rw [← h24]; exact ej
  | _ => rw [hst] at h; exact absurd h (by simp)

/-- **After `median3_rec`**: its result `cur[i]` the pivot, to the ancestor test or a partition's start, the limit
decremented. -/
theorem m3_step (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) (hA : AtK s k S σ xs m0 (m3 s) (PM3 PairAt 16 C.Le rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (PivNext s C.Le rt S L σ xs m0 k (g 21)) st := by
  obtain ⟨⟨hdf, h33, ⟨hL1, hL2⟩, σc, pre, cur, hrt, hloop⟩, hz, i, hi, e28⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wM3
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
  have hil : i < cur.length := by
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hi; exact hi
  have hA0 : (m3 s).rs[0]? = some (17, s.F + 8) := rfl
  have hAd : ∀ q ∈ (m3 s).dirty, q = (0, 0, s.F) := fun q h => List.mem_singleton.mp h
  have hfr : ∀ q ∈ limOf (m3 s), q.1 = 0 ∧ q.2.2 ≤ s.F := fun q hq => by
    rw [show limOf (m3 s) = [(0, 0, s.F)] by simp [limOf, m3, rs0], List.mem_singleton] at hq
    subst hq; exact ⟨rfl, le_rfl⟩
  set E := (m3 s).envAt k g st.data with hE
  have ej : ∀ x : Sym, m3Off x = true → x.eval E = BitVec.ofNat 64 (16 * i) := fun x hx => by
    simp only [m3Off, beq_iff_eq] at hx
    subst hx
    show BinOp.apply .sub .W64 (g 28) (g 20) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [e28, off, BitVec.add_comm, BitVec.add_sub_cancel]
  have hj : ∀ (lf : Leaf) B, edgeP (m3 s) B m3Off lf = true →
      ∃ j < cur.length, (sv (σOf B lf.S) 24).eval E = BitVec.ofNat 64 (16 * j) := fun _ B he =>
    ⟨i, hil, ej _ (σPiv_parts (edgeP_parts he).2.1).2.2.2.2⟩
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold m3Ok at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold m3Ok at h
  cases hst : lf.stop with
  | «at» i0 =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hi0, haz⟩, hea⟩, heb⟩ | ⟨⟨⟨hi0, hp0⟩, hp1⟩, hpA⟩
    · subst hi0
      have h23 : g 23 ≠ 0 := by
        have := condB_eval hc haz
        rw [ev_ancZ] at this
        exact of_decide_eq_false this
      exact .done _ (.inl (an_next hs hpre hS hA hA0 hAd hfr hm hdf hrt hloop h33 hL1 hL2 hz hpc hea heb h23 (hj lf)))
    · subst hi0
      have hpe : edgeP (m3 s) (pc s s.iPl (posOf i).1 (posOf i).2) m3Off lf = true := by
        unfold posOf
        split
        · exact hp0
        · split
          · exact hp1
          · exact hpA
      exact .done _ (.inr (pl_next hs hpre hS hA hA0 hAd hfr hm hdf hrt hloop h33 hL1 hL2 hz hil hpc
        hpe (ej _ (σPiv_parts (edgeP_parts hpe).2.1).2.2.2.2)))
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsK
