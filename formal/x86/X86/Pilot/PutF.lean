module

public import X86.Pilot.PutE

/-!
# `Mem::put`: an edge's `store` result

`stepF`: `w69` from `A69`: the `Err` exit (`A95`), the cell not linked (to `H56` or `H85`), or linked (`Ap 73`, before
the push). `Ap i`: the push's point `i` (73 before the capacity test, 78 at the push).
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

theorem walkE_step {v : W2} {g e p nx : Nat} {todo : List Nat} {mw : MemW} (he : e ≠ noEdge) (hn : ¬mw.ned ≤ e)
    (hed : mw.edges e = (p, nx)) : walkE v (g + 1) e todo mw = match mw.store p v with
      | .error x => some (.error x)
      | .ok (lk, m') => walkE v g nx (if lk then p :: todo else todo) m' := by
  rw [walkE]
  simp only [he, ↓reduceIte, hn, hed]
  rcases mw.store p v with x | ⟨lk, m'⟩ <;> rfl

variable [AllocModel] [XHostV]

/-- The push's point `i`: cell `p` to push on the `n` cells, `nx` the next edge. -/
structure Ap (i k : Nat) (m : MachineData) (st : MachineState) (P : BitVec 64) (cap n : Nat) (mw : MemW)
    (f g p nx : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rg : Rg m st P cap n
  r12 : reg st.data .r12 = BitVec.ofNat 64 nx
  r13 : reg st.data .r13 = BitVec.ofNat 64 p
  mm : Mm m st.data.dmem P cap n mw
  p32 : p < 2 ^ 32
  nx32 : nx < 2 ^ 32
  nlc1 : n + 1 + lc mw ≤ 2 ^ 32 + 1
  R : contW (vOf m) f (walkE (vOf m) g nx (p :: todoL st.data.dmem P n) mw) = R0 m

/-- The `Err` exit: the model failed; the work list's block live. -/
structure A95 (k : Nat) (m : MachineData) (st : MachineState) (P : BitVec 64) (cap : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 95)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  capw : word st.data.dmem (F m + BitVec.ofNat 64 16) = BitVec.ofNat 64 cap
  ptrw : word st.data.dmem (F m + BitVec.ofNat 64 24) = P
  cf : CallFrameOut m (F m) (ws m) (InMem m.dmem (MOf m)) st.data
  c1 : 1 ≤ cap
  cB : cap ≤ 2 ^ 34
  bnz : P ≠ 0
  bl : live st.data.dmem P = some (cap * 4)
  bm : Mapped st.data.dmem P (cap * 4)
  bn : NoWrap P (cap * 4)
  bg : Apart P (cap * 4) base size
  bold : ∀ i < cap * 4, InMem m.dmem (MOf m) (P + BitVec.ofNat 64 i) ∨ m.dmem.get? (P + BitVec.ofNat 64 i) = none
  err : ∃ x, R0 m = some (.error x)

theorem stepF {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState} {P : BitVec 64}
    {cap n : Nat} {mw : MemW} {f g e p nx : Nat} (hA : A69 k m st P cap n mw f g e p nx) :
    Eventually (stepX) (fun s => (∃ P' cap', A95 k m s P' cap') ∨ H56 k m s f g nx ∨ H85 k m s f ∨
      ∃ mw', Ap 73 k m s P cap n mw' f g p nx) st := by
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hA.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  let E := Env.ofMachine st.data [(F m, 120)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩] []
  have hm : Match E S69 st.data := by match_with using [S69] [hA.rsp] []
  ok_split w69_ok with cs0 k0 sp0 mem0 rg0 cs1 k1 sp1 mem1 rg1 cs2 k2 sp2 mem2 rg2
  have tg : E.load 0 48 1 = wordN st.data.dmem (F m + BitVec.ofNat 64 48) 1 := load_eqN (r := 0) rfl hFm (by decide)
  have lk : E.load 0 49 1 = wordN st.data.dmem (F m + BitVec.ofNat 64 49) 1 := load_eqN (r := 0) rfl hFm (by decide)
  have c48 := cmpB _ (Store.load1_lt E 0 48) 1 (by decide)
  have c49 := cmpB _ (Store.load1_lt E 0 49) 1 (by decide)
  have hr12 : E.regs .r12 = BitVec.ofNat 64 nx := hA.r12
  have hRg : Rg m st P cap n := ⟨hA.rsp, hA.r15, hA.r14, hA.rbx, hA.rbp, hA.vhi, hA.capw, hA.ptrw, hA.cf⟩
  have hW := hA.R
  rw [walkE_step hA.ne hA.elt hA.edge] at hW
  walk_open hp w69 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hc := hc1.1
    simp only [SBool.eval, Sym.eval, c48, decide_eq_true_eq] at hc
    rw [tg] at hc
    obtain ⟨x, hx⟩ := hA.err hc
    simp only [hx, contW] at hW
    refine .done _ (.inl ⟨P, cap, hpc1, (show rspOf st1.data = F m + BitVec.ofNat 64 8 by reg_fast [] []),
      by rw [hd1]; exact hA.capw,
      by rw [hd1]; exact hA.ptrw, ⟨by rw [hd1]; exact hA.cf.words, hm1.df.trans hA.cf.df,
        fun q hq hs => by rw [hd1]; exact hA.cf.kept q hq hs⟩, hA.c1, hA.cB, hA.bnz, by rw [hd1]; exact hA.bl,
      by rw [hd1]; exact hA.bm, hA.bn, hA.bg, hA.bold, ⟨x, hW.symm⟩⟩)
  all_goals
    have hd1 : st1.data.dmem = st.data.dmem := by
      first | exact hm1.dmem_eq hwf mem1 | exact hm1.dmem_eq hwf mem2
    have hrg1 : Rg m st1 P cap n := hRg.keep hd1 hm1.df
      ((show rspOf st1.data = F m + BitVec.ofNat 64 8 by reg_fast [] []).trans hA.rsp.symm)
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
    have h12 : reg st1.data .r12 = BitVec.ofNat 64 nx :=
      (show st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 by reg_fast [] []).trans hA.r12
    have h13 : reg st1.data .r13 = BitVec.ofNat 64 p :=
      (show st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 by reg_fast [] []).trans hA.r13
  · have h1 := hc1.1
    have h2 := hc1.2.1
    have h3 := hc1.2.2.1
    simp only [SBool.eval, Sym.eval, c48, c49, Bool.not_eq_true', decide_eq_false_iff_not] at h2 h3
    simp only [SBool.eval, Sym.eval, hr12, Bool.not_eq_true', CmpOp.apply, beq_eq_false_iff_ne, ne_eq] at h1
    rw [tg] at h3
    rw [lk] at h2
    obtain ⟨b, hst, hlb, hM'⟩ := hA.ok h3
    have hb : b = false := by
      cases b
      · rfl
      · simp only [↓reduceIte] at hlb; exact absurd hlb h2
    subst hb
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at hW
    have hnx : nx ≠ noEdge := fun hn => by rw [hn] at h1; exact h1 (by decide)
    exact .done _ (.inr (.inl ⟨hpc1, P, cap, n, memOf st.data.dmem (MOf m), hrg1, by rw [hd1]; exact hM', h12,
      hA.nx32, hnx, by rw [hd1]; exact hW⟩))
  · have h1 := hc1.1
    have h2 := hc1.2.1
    have h3 := hc1.2.2.1
    simp only [SBool.eval, Sym.eval, c48, c49, Bool.not_eq_true', decide_eq_false_iff_not] at h2 h3
    simp only [SBool.eval, Sym.eval, hr12, Bool.not_eq_false', CmpOp.apply, beq_iff_eq] at h1
    rw [tg] at h3
    rw [lk] at h2
    obtain ⟨b, hst, hlb, hM'⟩ := hA.ok h3
    have hb : b = false := by
      cases b
      · rfl
      · simp only [↓reduceIte] at hlb; exact absurd hlb h2
    subst hb
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at hW
    have hnx : nx = noEdge := by
      have := congrArg BitVec.toNat h1
      simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      have := hA.nx32
      unfold noEdge; omega
    unfold walkE at hW
    simp only [hnx, ↓reduceIte, contW] at hW
    exact .done _ (.inr (.inr (.inl ⟨hpc1, P, cap, n, memOf st.data.dmem (MOf m), hrg1, by rw [hd1]; exact hM',
      by rw [hd1]; exact hW⟩)))
  · have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [SBool.eval, Sym.eval, c48, c49, Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not] at h1 h2
    rw [tg] at h2
    rw [lk] at h1
    obtain ⟨b, hst, hlb, hM'⟩ := hA.ok h2
    have hb : b = true := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlb; rw [hlb] at h1; exact absurd h1 (by decide)
      · rfl
    subst hb
    simp only [hst, ↓reduceIte] at hW
    have hlc := lc_store hst hA.p32
    have hnl := hA.nlc
    simp only [↓reduceIte] at hlc
    exact .done _ (.inr (.inr (.inr ⟨_, hpc1, hrg1, h12, h13, by rw [hd1]; exact hM', hA.p32, hA.nx32, by omega,
      by rw [hd1]; exact hW⟩)))

end

end X86.Pilot.Put
