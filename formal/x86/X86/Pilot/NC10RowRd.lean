module

public import X86.Pilot.NC10RowDisp

/-!
# `New_call_10`'s row: a read's cell (`w335`, `w348`)

Read `e`'s entry `(o, col, both)` from its table, the cell `fp + offsets[o]` (32-bit), `mem.word`'s page lookup:
past the pages the zero cell (`At357` at once), else the page (`At348`) and the cell in it (`At357`). `cellP` is the
cell's address, `cell_ro` and `cell_val` its object and words (`memW`).
-/

namespace X86.Pilot.NC10RowRd

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp

@[expose] public section

/-- A cell's address: in its page, else the zero cell. -/
def cellP [Labels] (m : MachineData) (x : Nat) : BitVec 64 :=
  if x / 65536 < pagesN m then cellA m x else anA "33"

/-- Read `e`'s cell in row `R`. -/
abbrev cellE (m : MachineData) (R e : Nat) : Nat := cellOf m R (ent (tabOf m) e).1
/-- `both` as the byte the table holds. -/
abbrev bothN (tab e : Nat) : Nat := if (ent tab e).2.2 then 1 else 0

section
variable [AllocModel] [Labels] {m : MachineData} (hr : BPr m)
include hr

/-- **A cell**, an object the row reads. -/
theorem cell_ro {x : Nat} (hx : InPage m x) : RO m (cellP m x) 16 := by
  unfold cellP
  by_cases hq : x / 65536 < pagesN m
  · simp only [hq, ↓reduceIte]
    have := hx hq
    exact (hr.cells _ hq).sub (by omega) (by decide)
  · simp only [hq, ↓reduceIte]
    have h := hr.zR.sub (o := 0) (w := 16) (by decide) (by decide)
    rwa [BitVec.add_zero] at h

omit [AllocModel] hr in
/-- **A cell's limbs**: `mem.word`'s. -/
theorem cell_val (hbt : BPt m) (x : Nat) (hi : Bool) :
    word m.dmem (cellP m x + BitVec.ofNat 64 (if hi then 8 else 0)) = memW m x hi := by
  unfold cellP memW
  by_cases hq : x / 65536 < pagesN m
  · simp only [hq, ↓reduceIte]
  · simp only [hq, ↓reduceIte]
    rw [show word m.dmem (anA "33" + BitVec.ofNat 64 (if hi then 8 else 0)) =
      wordN m.dmem (anA "33" + BitVec.ofNat 64 (if hi then 8 else 0)) 8 from rfl,
      wordN_bytes hbt.z (by rw [zB_len]; cases hi <;> decide)]
    have := z_ent (if hi then 8 else 0) (by cases hi <;> decide)
    unfold nb at this
    rw [this]
    rfl

/-- A reads table: an object the row reads, its bytes, apart from `mem`. -/
theorem rd_obj (hbt : BPt m) (htab : tabOf m < 5 ∧ tabOf m ≠ 2) :
    RO m (anA (rdN (tabOf m))) (24 * (readsT (tabOf m)).length) ∧
    BytesAt m.dmem (anA (rdN (tabOf m))) (rdB (tabOf m)) ∧
    Apart (fw m 8) 24 (anA (rdN (tabOf m))) (24 * (readsT (tabOf m)).length) := by
  rcases tab4 htab.1 htab.2 with h | h | h | h <;> rw [h]
  · exact ⟨hr.r39, hbt.r39, hr.apart 17 26 (by decide) (by simp [objs])⟩
  · exact ⟨hr.r39, hbt.r39, hr.apart 17 26 (by decide) (by simp [objs])⟩
  · exact ⟨hr.r37, hbt.r37, hr.apart 17 24 (by decide) (by simp [objs])⟩
  · exact ⟨hr.r38, hbt.r38, hr.apart 17 25 (by decide) (by simp [objs])⟩

/-- A read's cell is in its page. -/
theorem cell_in {R e : Nat} (hR : R < nRows m) (htab : tabOf m < 5 ∧ tabOf m ≠ 2) (he : e < (readsT (tabOf m)).length) :
    InPage m (cellE m R e) := by
  refine hr.cellOk R hR _ ?_
  unfold cellsRead
  simp only [show tabOf m ≠ 5 by omega, htab.2, ↓reduceIte]
  refine List.mem_map.mpr ⟨(readsT (tabOf m))[e], List.getElem_mem he, ?_⟩
  simp only [cellE, ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]

end

/-! ## The reads' cuts -/

section
variable [AllocModel] [XHost]

/-- What a read keeps from 335 to its slots (357): `At335`'s, RDI the entry, R8 `col`, R9's low byte `both`. -/
structure RdB (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i e : Nat) (st : MachineState) :
    Prop where
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  tab : tabOf m < 5 ∧ tabOf m ≠ 2
  elt : e < (readsT (tabOf m)).length
  rdi : reg st.data .rdi = (Labels.label (rdL (tabOf m))).toBitVec + BitVec.ofNat 64 (24 * e)
  rdx : reg st.data .rdx = (Labels.label (rdL (tabOf m))).toBitVec + BitVec.ofNat 64 (24 * (readsT (tabOf m)).length)
  rsi : reg st.data .rsi = fw m 8
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tabOf m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rbp : reg st.data .rbp = chE m t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  ofs : ∀ q < 3, wordN st.data.dmem (G m + BitVec.ofNat 64 (276 + 4 * q)) 4 = BitVec.ofNat 64 (offs m (rowOf t j i) q)
  vals : SlotsW cv m (rowOf t j i) (vP m p i)
    (fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨
      ReadsW (tabOf m) e k) st.data.dmem
  r8 : reg st.data .r8 = BitVec.ofNat 64 (ent (tabOf m) e).2.1
  r9 : ∃ x, reg st.data .r9 = BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 (bothN (tabOf m) e)))

/-- **A read's page** (348): its cell's number in R10, its page's in R11, the page in `mem`. -/
structure At348 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i e : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 348)
  b : RdB k cv m t j c p i e st
  r10 : reg st.data .r10 = BitVec.ofNat 64 (cellE m (rowOf t j i) e)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (cellE m (rowOf t j i) e / 65536)
  pg : cellE m (rowOf t j i) e / 65536 < pagesN m

/-- **A read's slots** (357): its cell's address in R15. -/
structure At357 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i e : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 357)
  b : RdB k cv m t j c p i e st
  r15 : reg st.data .r15 = cellP m (cellE m (rowOf t j i) e)

/-- `RdB` through a walk that writes nothing and keeps its registers. -/
theorem RdB.keep {k : Nat} {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat} {c p : BitVec 64}
    {i e : Nat} {st st1 : MachineState} (h : RdB k cv m t j c p i e st) {R : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine st.data ((G m, 392) :: R) (fun _ => 0) 0) S st1.data)
    (hwf : (Env.ofMachine st.data ((G m, 392) :: R) (fun _ => 0) 0).WF)
    (hk : NC10StageWalks.keeps S [.rax, .rcx, .rdx, .rsi, .rdi, .rbx, .rbp, .r8, .r9, .r12, .r13, .r14] = true)
    (hmem : S.mem = []) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 8) : RdB k cv m t j c p i e st1 := by
  have hdm : st1.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  have hF1 := h.fix.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hdm])
    (fun q hq => by rw [hdm]; exact hq) hsp
  obtain ⟨x9, h9⟩ := h.r9
  exact ⟨hF1, h.lt, h.tab, h.elt, (kreg hm hk (by simp)).trans h.rdi, (kreg hm hk (by simp)).trans h.rdx,
    (kreg hm hk (by simp)).trans h.rsi, (kreg hm hk (by simp)).trans h.rax, (kreg hm hk (by simp)).trans h.rcx,
    (kreg hm hk (by simp)).trans h.rbx, (kreg hm hk (by simp)).trans h.rbp, (kreg hm hk (by simp)).trans h.r12,
    (kreg hm hk (by simp)).trans h.r13, (kreg hm hk (by simp)).trans h.r14,
    CallFrame.walk1 h.cf hm hwf (lim := []) (by simp only [writesWithin, hmem, List.all_nil]) (r := 0) rfl rfl rfl,
    fun q hq => by rw [hdm]; exact h.ofs q hq, fun k' hkw hk' => by rw [hdm]; exact h.vals k' hkw hk',
    (kreg hm hk (by simp)).trans h.r8, ⟨x9, (kreg hm hk (by simp)).trans h9⟩⟩

end

end

end X86.Pilot.NC10RowRd
