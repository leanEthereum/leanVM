module

public import ProverAsm.Layout.TableFill.Keccak.Cuts
public import ProverAsm.Layout.TableFill.Memcpy
public import ProverAsm.Layout.FillJob.Block.Buf

/-!
# `KeccakTable::fill`: the windows' array and the padding block in the frame

The loops write more words than a cut can name: the cuts carry them as facts on the data. `ArrAt c o i d`: the
windows' array at frame offset `o`, its first `i` entries (a window's tag, and for a window of the height its address).
`PadAt c o i d`: the padding block at frame offset `o`, its first `i` columns, each `RUN` copies of the padding row's
word. `frame_keep`: a frame byte off a leaf's writes is as at the cut; `tls_keep`: a frame byte is as at a call of the
runtime (`RtPost`).
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (inRange_sub)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The windows' array at frame offset `o`**, its first `i` entries: window `j`'s tag (`1` for a window of the
height, `0` for an empty one) and, for a window of the height, its address. -/
def ArrAt (c : Call) (o i : Nat) (d : DataMem) : Prop :=
  ∀ j < i, UsizeAt d (fb O c + BitVec.ofNat 64 (o + 16 * j)) (if (c.win j).2 = 0 then 0 else 1) ∧
    ((c.win j).2 ≠ 0 → UsizeAt d (fb O c + BitVec.ofNat 64 (o + 16 * j + 8)) (c.win j).1.toNat ∧
      (c.win j).2 = c.a.height)

/-- **The padding block at frame offset `o`**, its first `i` columns: column `j`'s `32` words each the padding row's
word `j`. -/
def PadAt (c : Call) (o i : Nat) (d : DataMem) : Prop :=
  ∀ j < i, ∀ t < 32, ∀ s < 8, d.get? (fb O c + BitVec.ofNat 64 (o + 256 * j + 8 * t + s)) =
    some (Sym.byteOf (kWord (c.kind.padding.getD j 0)) s)

omit [Kraken.Labels] in
/-- A `usize` moved: the bytes at `a'` of `d'` those at `a` of `d`. -/
theorem usize_move {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (he : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : UsizeAt d' a' n :=
  ⟨h.1, fun i hi => by
    rw [he i (by rw [NativeRustc.length_wordBytes] at hi; exact hi)]
    exact h.2 i hi⟩

omit [Kraken.Labels] in
/-- **The array moved**: the bytes at frame offset `o'` of `d'` those at `o` of `d`. -/
theorem ArrAt.move {c : Call} {o o' i : Nat} {d d' : DataMem} (h : ArrAt c o i d)
    (he : ∀ x < 16 * i, d'.get? (fb O c + BitVec.ofNat 64 (o' + x)) = d.get? (fb O c + BitVec.ofNat 64 (o + x))) :
    ArrAt c o' i d' := fun j hj => by
  obtain ⟨h1, h2⟩ := h j hj
  refine ⟨usize_move h1 fun t ht => ?_, fun hne => ⟨usize_move (h2 hne).1 fun t ht => ?_, (h2 hne).2⟩⟩
  · rw [addr_add, addr_add, show o' + 16 * j + t = o' + (16 * j + t) by omega,
      show o + 16 * j + t = o + (16 * j + t) by omega]
    exact he _ (by omega)
  · rw [addr_add, addr_add, show o' + 16 * j + 8 + t = o' + (16 * j + 8 + t) by omega,
      show o + 16 * j + 8 + t = o + (16 * j + 8 + t) by omega]
    exact he _ (by omega)

omit [Kraken.Labels] in
/-- **The array kept** where the bytes are. -/
theorem ArrAt.keep {c : Call} {o i : Nat} {d d' : DataMem} (h : ArrAt c o i d)
    (he : ∀ x < 16 * i, d'.get? (fb O c + BitVec.ofNat 64 (o + x)) = d.get? (fb O c + BitVec.ofNat 64 (o + x))) :
    ArrAt c o i d' :=
  h.move he

omit [Kraken.Labels] in
/-- **The padding block moved**: the bytes at frame offset `o'` of `d'` those at `o` of `d`. -/
theorem PadAt.move {c : Call} {o o' i : Nat} {d d' : DataMem} (h : PadAt c o i d)
    (he : ∀ x < 256 * i, d'.get? (fb O c + BitVec.ofNat 64 (o' + x)) = d.get? (fb O c + BitVec.ofNat 64 (o + x))) :
    PadAt c o' i d' := fun j hj t ht s hs => by
  rw [show o' + 256 * j + 8 * t + s = o' + (256 * j + 8 * t + s) by omega, he _ (by omega),
    show o + (256 * j + 8 * t + s) = o + 256 * j + 8 * t + s by omega]
  exact h j hj t ht s hs

omit [Kraken.Labels] in
/-- **The padding block kept** where the bytes are. -/
theorem PadAt.keep {c : Call} {o i : Nat} {d d' : DataMem} (h : PadAt c o i d)
    (he : ∀ x < 256 * i, d'.get? (fb O c + BitVec.ofNat 64 (o + x)) = d.get? (fb O c + BitVec.ofNat 64 (o + x))) :
    PadAt c o i d' :=
  h.move he

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **A frame byte off a leaf's writes** (in the frame or in `filled`) is as at the cut. -/
theorem frame_keep {A : Cut2} {g : Nat → BitVec 64} (hfx : Fixed c.m0 O.fsz g) (hAr : A.rs = rsH O)
    (hAro : A.ro = roH) {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∨ q = (10, 0, 8)) {d0 : MachineData}
    (hwf : (A.envAt k g d0).WFRo) {d d' : DataMem} (hso : SameOutside d d' (InLim (A.envAt k g d0) lim)) {o : Nat}
    (ho : o < O.fsz + 8) (hout : ∀ q ∈ lim, q.1 = 0 → o < q.2.1 ∨ q.2.2 ≤ o) :
    d'.get? (fb O c + BitVec.ofNat 64 o) = d.get? (fb O c + BitVec.ofNat 64 o) := by
  have hnw := frame_nw he hS (O := O)
  unfold NoWrap at hnw
  have hg : g 17 = fb O c := eq_sub_of_add_eq hfx.base
  have h0 : (A.envAt k g d0).regions[0]? = some (fb O c, O.fsz + 8) := by
    change (A.regions g)[0]? = _
    rw [Cut.regions_get, hAr]
    simp only [rsH, List.getElem?_cons_zero, Option.map_some, hg]
  refine hso _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  rcases hl q hq with hq0 | rfl
  · rw [hq0, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    rcases hout q hq hq0 with h | h <;> omega
  · have h10 : (A.envAt k g d0).regions[10]? = some (g 25, 8) := by
      change (A.regions g)[10]? = _
      rw [Cut.regions_get, hAr]
      rfl
    simp only at hb h1 h2
    rw [h10, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hd := hwf.disjointOf 10 0 (g 25) (fb O c) 8 (O.fsz + 8) (by
      show 10 ∉ A.ro
      rw [hAro]; decide) (by decide) h10 h0
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

/-- **A frame byte across a call of the runtime** (RSP the frame's base, `RtPost`): as at the call. -/
theorem tls_keep {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) {σ' : RtState} {G : BitVec 64 → Prop} (hG : ∀ p, ¬ G p)
    {d1 d2 : MachineData} (hpost : RtPost c.rt Sr c.σ σ' G d1 d2) (hrsp : rspOf d1 = fb O c)
    (hk : Kept c.m0.dmem d1.dmem) {o : Nat} (ho : o < O.fsz + 8) :
    d2.dmem.get? (fb O c + BitVec.ofNat 64 o) = d1.dmem.get? (fb O c + BitVec.ofNat 64 o) := by
  have hfb := fb_toNat he hS (O := O)
  have h0 := he.rtPre.1.1
  have hnw := frame_nw he hS (O := O)
  unfold NoWrap at hnw
  have hin : InRange (fb O c) (O.fsz + 8) (fb O c + BitVec.ofNat 64 o) := by
    rw [inRange_iff (frame_nw he hS), toNat_add_ofNat _ _ (by omega)]
    omega
  refine hpost.2.2.2.1 _ fun h => ?_
  rcases h with h | h | h | h
  · exact frame_not_out he hS hin (.inl h)
  · unfold scratch at h
    rw [hrsp, inRange_iff (by rw [rsp_sub (by omega), hfb]; omega), rsp_sub (by omega), hfb,
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact hG _ h
  · have := hk _ (frame_mapped he hS (O := O) o ho)
    simp_all
/-- **An edge between two cuts with the head's regions and aliases, writing the frame and `filled`**: `head_edge`
for a leaf that sets `filled`; the facts `P'` from memory changed only on the call's stack and in the bytes the fill
writes. -/
theorem fill_edge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hBr : B.rs = rsH O) (hBa : B.aliases = aliasH O) (hBb : B.bounds = [])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 26 ≤ q.1)
    (hok : edgeOk2 σ A B 11 S [(0, 0, O.fsz), (10, 0, 8)] = true)
    (hcov : (A.dirty ++ [(0, 0, O.fsz), (10, 0, 8)]).all (covered σ [] A B) = true)
    (hP : (∀ p, ¬ scratchRet c.m0 c.S p → ¬ InRegions c.ws p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      st'.data.df = st.data.df → Kept st.data.dmem st'.data.dmem → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) st' := by
  let env := A.envAt k g st.data
  let g' := gOf σ env
  let envB := B.envAt k g' st'.data
  have hl : ∀ q ∈ [(0, 0, O.fsz), (10, 0, 8)], q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simpa using hq
  have hg : ∀ j < 26, g' j = g j := fun j hj => by
    show (sv σ j).eval env = g j
    rw [sv, lookup_none fun q hq e => by have := hσ q hq; omega]
    rfl
  have hww : writesWithin S [(0, 0, O.fsz), (10, 0, 8)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hso := hm.sameOutside_within hA.wf hww
  have hb : ∀ r j n, (rsH O)[r]? = some (j, n) → j < 26 → envB.base r = env.base r := fun r j n h hj => by
    rw [rsH_base hBr g' st'.data h, rsH_base hAr g st.data h, hg j hj]
  have hb1 : env.base 1 = c.ctx := by
    rw [rsH_base hAr g st.data (r := 1) (j := 4) (n := 96) rfl]
    exact hA.fixed.regs .rsi
  have hfix : ∀ p, ¬ scratchRet c.m0 c.S p → ¬ InRegions c.ws p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p h1 h2 => hso p fun h => by
      rcases lim_ws he hS hA hAr hAa hl h with h | h
      · exact h1 h
      · exact h2 h
  have hal : ∀ q ∈ B.aliases, q.1.eval envB = envB.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    rw [hBa]
    refine alias_carry (hb 1 4 96 rfl (by decide)) (hb 8 23 8 rfl (by decide)) (hb 9 24 _ rfl (by decide))
      (hb 10 25 8 rfl (by decide)) (fun o ho => load_congr (hb 1 4 96 rfl (by decide)) fun i hi => ?_)
      (aliasH_of_match hA.m (by rw [show A.S.aliases = A.aliases from rfl, hAa]))
    rw [hb1]
    have hrd := he.ctxReads (o + i) (by omega)
    exact hfix _ (off_reads he hrd).2 (he.readsOff _ hrd).2.2.1
  exact At2.next (B := B) (σ := σ) (p := 11) (lim := [(0, 0, O.fsz), (10, 0, 8)]) (H' := fun _ _ => False) hA hm hpc
    hok (fresh2_none (by rw [hBr]; rfl)) hal (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a h => covered_cov (ex := []) (H := fun _ => False) (H' := fun _ => False) (fun _ _ => rfl) hcov
      (fun _ h => h) a h) (hP hfix hm.df (hm.kept_ro hA.wf))

end

end

end ProverAsm.Layout.TableFill.Keccak
