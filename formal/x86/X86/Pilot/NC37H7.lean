module

public import X86.Pilot.NC37H6

/-!
# `induce_basis`' tables task: the slot's words, and `free` of `what`

`w228b` after the products loop: `(low, high)` staged at 240 (`what`'s capacity nonzero, its skip refuted), then
`free(what)` (`toA245`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

/-- The frame's table at the slot's store: the query, the slot's words. -/
def tbW (m : MachineData) (i cL : Nat) (pL pH : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1)), (240, BitVec.ofNat 64 cL), (248, pL),
    (256, BitVec.ofNat 64 (L8 m)), (264, BitVec.ofNat 64 (nH m)), (272, pH), (280, BitVec.ofNat 64 (nH m))]

section
variable [XHostV] [AllocModel]

/-- Back from `free(what)`: the slot's words staged, `low` and `high` live. -/
structure A245 (k : Nat) (m : MachineData) (i cL : Nat) (pL pH : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 245)
  q : QS m i [(pL, cL * 8), (pH, nH m * 16)] (tbW m i cL pL pH) st.data
  rbx : reg st.data .rbx = cw m 16
  r13 : reg st.data .r13 = reg m .rdx
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  c63 : cL * 8 < 2 ^ 63
  le : L8 m ≤ cL
  lv : vals st.data.dmem pL (L8 m) = lowL m i
  hw : ∀ j < nH m, ∀ h < 2, word st.data.dmem (pH + BitVec.ofNat 64 (16 * j + 8 * h)) = hiW m i j h

/-- **The slot's words and `free(what)`**. -/
theorem toA245 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost)
    {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} {c2 : Nat}
    {p2 pH : BitVec 64} (st : MachineState) (hA : A228 k m i p cL pL c2 p2 pH st) :
    Eventually (stepX) (A245 k m i cL pL pH) st := by
  have hq := hA.q
  have hie := hq.ie
  have hm64 := hpre.mu64
  obtain ⟨hwf, hm, hld⟩ := e0 hpre hq (Host.addrOf (k + 245)).toBitVec
  have htw : WordsAt st.data.dmem (B m) (tbH m i cL pL c2 p2 pH) := hq.tw
  have lt : ∀ o v, (o, v) ∈ tbH m i cL pL c2 p2 pH →
      (E0 m st.data (Host.addrOf (k + 245)).toBitVec).load 0 o 8 = v := fun o v h =>
    (hld o (by have := tbH_le (o, v) h; exact this.2)).trans (htw (o, v) h)
  have lf : ∀ o v, (o, v) ∈ NC37Model.fw m → (E0 m st.data (Host.addrOf (k + 245)).toBitVec).load 0 o 8 = v :=
    fun o v h => (hld o (by have := fw_le (o, v) h; dsimp only at this; omega)).trans (hq.bs.fw (o, v) h)
  refine walk_then hp w228b hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w228b_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have c := hl.2.1.1
    dsimp only at c
    rw [ev_cmp, ev_load, ev_lit, lt 152 (BitVec.ofNat 64 (mu m + 1)) (by simp [tbH, tb167]), eqN, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show mu m + 1 < 2 ^ 64 by omega_only [hm64])] at c
    simp only [decide_eq_true_eq] at c
    omega
  have hm1 : Match (E0 m st.data (Host.addrOf (k + 245)).toBitVec) w228b.S1 st1.data := hl.1
  have hpc1 := hl.2.2
  obtain ⟨hbs1, hfb1, htw1, hbw1, -, -⟩ := qs_frame hpre hq rfl hm1 hwf o16 (by decide)
    (by simp [wordsAvoid, ws]) htw (by simp [wordsAvoid, tbH, tb167, vecT])
  have hW : ∀ o, o + 8 ≤ 384 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w228b.S1.mem 0 o 8).eval (E0 m st.data (Host.addrOf (k + 245)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 384) (by rw [o17]; rfl) rfl ho
  have htw1' : WordsAt st1.data.dmem (B m) (tbW m i cL pL pH) := by
    intro q hq'
    simp only [tbW, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact htw1 (24, BitVec.ofNat 64 i) (by simp [tbH, tb167])
    · exact htw1 (192, BitVec.ofNat 64 (i + 1)) (by simp [tbH, tb167])
    · rw [hW 240 (by decide), o9]; exact lt 216 (BitVec.ofNat 64 cL) (by simp [tbH, tb167, vecT])
    · rw [hW 248 (by decide), o10]; exact lt 224 pL (by simp [tbH, tb167, vecT])
    · rw [hW 256 (by decide), o11]; exact lt 232 (BitVec.ofNat 64 (L8 m)) (by simp [tbH, tb167, vecT])
    · rw [hW 264 (by decide), o12]; exact lt 88 (BitVec.ofNat 64 (nH m)) (by simp [tbH])
    · rw [hW 272 (by decide), o13]; exact lt 96 pH (by simp [tbH])
    · rw [hW 280 (by decide), o14]; exact hA.r15
  have hcf1 := hbs1.cf
  have hkm1 := hcf1.kept
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ o4).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = p := (hm1.regs .rdi _ o3).trans hA.rbp
  have hdf1 : st1.data.df = false := hcf1.df.trans hpre.stk.df
  have m1 : (p, 8 * (mu m + 1)) ∈ [(p, 8 * (mu m + 1)), (pL, cL * 8), (pH, nH m * 16)] := by simp
  have hB := hfb1.blk _ m1
  have hp0 : 0 < 8 * (mu m + 1) := by omega
  have hP := preFree hpre hkm1 hsp1 hdf1 hB hp0 hdi1
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some (8 * (mu m + 1)) := by rw [hdi1]; exact hB.lv
  have hne : reg st1.data .rdi ≠ 0 := by rw [hdi1]; exact hB.ne
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun a => InRange (reg st1.data .rdi) (8 * (mu m + 1)) a ∨
    InRange base size a ∨ InRange (Alloc.win st1.data) stack a) (Rf := InRange (reg st1.data .rdi) (8 * (mu m + 1)))
    (fun d' hq' => ⟨(hq'.2 _ hlv hne).2.2.2.1, (hq'.2 _ hlv hne).2.2.2.2⟩) (fun q hq' j' hj hx => ?_)
    fun st2 hpc2 hsp2 hq2 hcfo hcs2 => .done _ ?_
  · have hpl := ws_le q hq'
    obtain ⟨h1, -, -⟩ := frame_byte hpre hkm1 (o := q.1) (j := j') (by omega)
    rcases hx with h | h | h
    · rw [hdi1] at h
      rw [blk_none hB h] at h1
      exact absurd h1 (by decide)
    · exact fr_notCall hpre hkm1 (o := q.1) (by omega) hpl.2 hj (.inr (.inl h))
    · exact fr_notCall hpre hkm1 (o := q.1) (by omega) hpl.2 hj (.inr (.inr (freeW hpre hsp1 h)))
  obtain ⟨-, -, hlq, hfr2, hsav⟩ := hq2.2 _ hlv hne
  rw [hdi1] at hlq hfr2 hsav hcfo
  have hpw : List.Pairwise (fun x y : BitVec 64 × Nat => Apart x.1 x.2 y.1 y.2)
      [(p, 8 * (mu m + 1)), (pL, cL * 8), (pH, nH m * 16)] := hfb1.pw
  obtain ⟨ha, -⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hbs2, hfb2, htw2, hbw2⟩ := after_free hpre hbs1 hie hfb1 m1
    (hfr2.mono fun a h => h.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h =>
      .inr (.inr (freeW hpre hsp1 h))) hcfo hsav.2.1 hlq (bl' := [(pL, cL * 8), (pH, nH m * 16)])
    (.cons _ (.cons_cons _ (.cons_cons _ .slnil)))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.symm (ha _ (by simp))
      · exact Or.symm (ha _ (by simp))) htw1' (fun q hq' => by
        simp only [tbW, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega,
          by dsimp only; omega⟩)
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hcs2
  refine ⟨hpc2, ⟨hq.si, hie, hbs2, by rw [hsp2, hsp1, BitVec.add_assoc]; rfl,
      (hcs .r12 rfl).trans ((hm1.regs .r12 _ o5).trans (eval_ptr rfl 288)), hfb2, htw2⟩,
    (hcs .rbx rfl).trans ((hm1.regs .rbx _ o2).trans (lf 168 (cw m 16) (by simp [NC37Model.fw]))),
    (hcs .r13 rfl).trans ((hm1.regs .r13 _ o6).trans (lf 184 (reg m .rdx) (by simp [NC37Model.fw]))),
    (hcs .r14 rfl).trans ((hm1.regs .r14 _ o7).trans (lt 24 (BitVec.ofNat 64 i) (by simp [tbH, tb167]))), hA.c63,
    hA.le, ?_,
    fun j hj h hh => ?_⟩
  · rw [vals_of (fun o ho => (hbw2 (pL, cL * 8) (by simp) o ho).trans (hbw1 (pL, cL * 8) (by simp) o ho))
      (by have := hA.le; dsimp only; omega)]
    exact hA.lv
  · rw [(hbw2 (pH, nH m * 16) (by simp) _ (by dsimp only; omega)).trans
      (hbw1 (pH, nH m * 16) (by simp) _ (by dsimp only; omega))]
    exact hA.hw j hj h hh

end

end

end X86.Pilot.NC37Model
