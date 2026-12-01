module

public import X86.Cfg.PoolRelDEnd2

/-!
# The dispatcher's plain stores: `started` and `publish`'s job, `counter`, `running`

`RelP.dstore`: after a plain store of the dispatcher to a pool word before `publish`'s publication (the protocol's
`post` false, no range held), the relation with the dispatcher dirty, for any next protocol state with the same
threads and counts and the words given. `words_pub`: the words after `publish`'s store at position `q` (90..94, 96:
the job's four words, `counter = 0`, `running = T - 1`), the position past it `q'`. Site lemmas: `site_dPubStore`
(the six stores, stuttering sites), `site_dSetStarted` (86, `started = 1`: `setStarted` to `publish` at 90).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem dcode86 : code.drop 86 =
    .instr (.regular .W64 .W8 (.mov (.mem (ripAdd poolL 64)) (.imm (.int64 1)))) :: code.drop 87 := by rfl

theorem dcode90 : code.drop 90 =
    .instr (.regular .W64 .W64 (.mov (.mem (rip0 poolL)) (.regOrMem (.reg (.low .rbx .W64))))) :: code.drop 91 := by
  rfl

theorem dcode91 : code.drop 91 =
    .instr (.regular .W64 .W64 (.mov (.mem (ripAdd poolL 8)) (.regOrMem (.reg (.low .r13 .W64))))) ::
      code.drop 92 := by rfl

theorem dcode92 : code.drop 92 =
    .instr (.regular .W64 .W64 (.mov (.mem (ripAdd poolL 16)) (.regOrMem (.reg (.low .r14 .W64))))) ::
      code.drop 93 := by rfl

theorem dcode93 : code.drop 93 =
    .instr (.regular .W64 .W64 (.mov (.mem (ripAdd poolL 24)) (.regOrMem (.reg (.low .r15 .W64))))) ::
      code.drop 94 := by rfl

theorem dcode94 : code.drop 94 =
    .instr (.regular .W64 .W64 (.mov (.mem (ripAdd poolL 32)) (.imm (.int64 0)))) :: code.drop 95 := by rfl

theorem dcode96 : code.drop 96 =
    .instr (.regular .W64 .W32 (.mov (.mem (ripAdd poolL 60)) (.regOrMem (.reg (.low .rax .W32))))) ::
      code.drop 97 := by rfl

theorem ite_t {α : Sort _} {P : Prop} [Decidable P] (h : P) (u v : α) : (if P then u else v) = u := by simp [h]

theorem ite_f {α : Sort _} {P : Prop} [Decidable P] (h : ¬ P) (u v : α) : (if P then u else v) = v := by simp [h]

/-- The byte a store of `y` writes, read back. -/
theorem loadInt_store8 (d : DataMem) (a : BitVec 64) (y : BitVec 8) :
    Mem.loadInt (Mem.storeInt d a 1 y.toInt) a 1 = some (y.toNat : Int) := by
  have hx : (y.setWidth 64).setWidth (8 * 1) = y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := y.isLt
    omega
  have h : ∀ i < 1, (Mem.storeInt d a 1 y.toInt).get? (a + BitVec.ofNat 64 i) =
      some (X86.Sym.byteOf (y.setWidth 64) (0 + i)) := by
    intro i hi
    rw [X86.Sym.get?_storeInt _ _ _ _ _ (by decide), BitVec.add_comm a, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    simp only [hi, ↓reduceIte]
    have := X86.Sym.toBytes_setWidth (y.setWidth 64) 1 i hi
    rwa [hx] at this
  rw [X86.Sym.loadInt_of_get? _ _ 1 _ h, X86.Sym.ofBytes_byteOf]
  congr 2
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_setWidth]
  have := y.isLt
  omega

/-- The ghost with the dispatcher `i` dirty. -/
abbrev gD (g : Ghost) (i : Nat) : Ghost := { g with dirty := fun j ↦ if j = i then true else g.dirty j }

variable [Host]

/-- A pool word's address is aligned as its offset. -/
theorem poolA_al {e : Env} {O : Oracle} (he : EnvOk e O) {o : Int64} {n : Nat} (h : o.toBitVec.toNat % 8 + n ≤ 8) :
    (poolA o).toNat % 8 + n ≤ 8 := by
  have hL := he.poolAl
  unfold poolA
  rw [Int64.toBitVec_add, BitVec.toNat_add]
  omega

/-- A pool word is data memory. -/
theorem RelP.poolLoad {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) {o : Int64} {n : Nat} (ho : o.toBitVec.toNat + n ≤ 65) :
    (Mem.loadInt x.1.1.mem (poolA o) n).isSome :=
  X86.Sym.loadInt_isSome_of_get? _ _ _ fun i hi ↦
    h.mapped _ (hc.poolApart _ (poolB_of (inRange_lt hi (by omega)) ho)).2

/-- **After a plain store of the dispatcher to a pool word** before the publication (no range held): the relation
with the dispatcher dirty, the next protocol state `ps'` (in `publish`, the same threads, ranges and counts) and
position `q'`, its words given. -/
theorem RelP.dstore {c : Ctx} (hc : CtxOk c) {x : DState} {ps ps' : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {t : Thread} (ht : x.1.1.threads c.i0 = some t)
    (hbj : x.2 c.i0 = false) {o : Int64} {n : Nat} {xv : Int} (hn : n ≤ 8) (ho : o.toBitVec.toNat + n ≤ 65)
    {s1 : MachineState} (hm : s1.data.dmem = Mem.storeInt x.1.1.mem (poolA o) n xv) {q' : Nat}
    (hd' : ps'.d = .publish) (hq' : q' ≠ 34) (hpre : ps.d.post = false) (hlk : ps.d.locked = true)
    (hws : ps'.ws = ps.ws)
    (hdone : ps'.done = ps.done) (hbud : ps'.budget = ps.budget) (hctr : ps'.counter = ps.counter)
    (words : Words c ps' { a with qd := q' } (Mem.storeInt x.1.1.mem (poolA o) n xv))
    (hst : t.status = dStatus ps'.d)
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf (x.1.1.after c.i0 t s1) (gD x.1.2 c.i0) c.i0 { t with cpu := s1.data, pc := s1.pc }, dGoal c ps'.d q',
        dW c, fun _ ↦ True⟩) :
    RelP c ((x.1.1.after c.i0 t s1, gD x.1.2 c.i0), x.2) ps' { a with qd := q' }
      (upd f c.i0 (some ⟨locOf (x.1.1.after c.i0 t s1) (gD x.1.2 c.i0) c.i0 { t with cpu := s1.data, pc := s1.pc },
        dGoal c ps'.d q', dW c, fun _ ↦ True⟩)) := by
  have hσm : (x.1.1.after c.i0 t s1).mem = Mem.storeInt x.1.1.mem (poolA o) n xv := hm
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (h.poolLoad hc ho)
  have hdom : ∀ p, ((x.1.1.after c.i0 t s1).mem.get? p).isSome = (x.1.1.mem.get? p).isSome := fun p ↦ by
    rw [hσm]; exact dom_store hv0 p
  have hpo' : ps'.d.post = ps.d.post := by rw [hd', hpre]; rfl
  have hnil := h.hold.pre hpre
  refine h.dstep hc hinv ht hbj (t' := { t with cpu := s1.data, pc := s1.pc }) rfl rfl rfl
    (fun p hp ↦ .inl (poolB_store hn ho (by rw [← hσm]; exact hp))) hdom (fun _ _ _ ↦ Iff.rfl) rfl hws hdone rfl
    hbud rfl rfl (by rw [hσm]; exact words)
    (ghost_same h.ghost rfl hdom hpo' (by rw [hd', hlk]; rfl) rfl rfl fun j hj ↦ ⟨?_, hd', hq'⟩)
    { sub := fun j r hr ↦ by rw [hnil j] at hr; cases hr
      pre := fun _ j ↦ hnil j
      wk := fun _ d _ _ _ hne ↦ absurd (hnil d.tid) hne
      task := fun k d w s e hd hw hph ↦ by
        have := h.hold.task k d w s e hd (by rw [← hws]; exact hw) hph
        rw [hnil] at this
        cases this
      dtask := fun s e hs ↦ by rw [hd'] at hs; cases hs
      other := fun j _ _ ↦ hnil j }
    (fun b hb ↦ by
      rcases hb with hb | hb
      · rw [hd'] at hb; cases hb
      · rw [hws] at hb; exact h.claimB b (.inr hb))
    (by rw [hctr]; exact h.ctrLt) (fun hp ↦ by rw [hpo', hpre] at hp; cases hp) hst hev
  by_cases e : j = c.i0
  · exact e
  · have : x.1.2.dirty j = true := by simpa [gD, e] using hj
    exact (h.ghost.dirty j this).1

theorem ite_set {m : DataMem} {o : Int64} {n : Nat} {P : Prop} [Decidable P] {u w : Nat} (hP : P)
    (hx : wordIs m o n u) : wordIs m o n (if P then u else w) := by
  rw [ite_t hP]; exact hx

theorem ite_keep {m : DataMem} {o1 o2 : Int64} {n1 n2 : Nat} {x : Int} {P P' : Prop} [Decidable P] [Decidable P']
    {u w : Nat} (hPP : P' ↔ P) (hn1 : n1 ≤ 8) (hn2 : n2 ≤ 8)
    (h : o1.toBitVec.toNat + n1 ≤ o2.toBitVec.toNat ∨ o2.toBitVec.toNat + n2 ≤ o1.toBitVec.toNat)
    (h1 : o1.toBitVec.toNat + n1 ≤ 65) (h2 : o2.toBitVec.toNat + n2 ≤ 65) (hw : wordIs m o1 n1 (if P then u else w)) :
    wordIs (Mem.storeInt m (poolA o2) n2 x) o1 n1 (if P' then u else w) := by
  rw [ite_iff hPP]; exact wordIs_store hn1 hn2 h h1 h2 hw

/-- `publish`'s stores: at position `q`, the word at `o` (`n` bytes) set to `v`, the position past it `q'`. -/
def PubCase (c : Ctx) (q q' : Nat) (o : Int64) (n v : Nat) : Prop :=
  (q = 90 ∧ q' = 91 ∧ o = 0 ∧ n = 8 ∧ v = c.F.fn.toBitVec.toNat) ∨
    (q = 91 ∧ q' = 92 ∧ o = 8 ∧ n = 8 ∧ v = c.F.data.toNat) ∨ (q = 92 ∧ q' = 93 ∧ o = 16 ∧ n = 8 ∧ v = c.F.n) ∨
    (q = 93 ∧ q' = 94 ∧ o = 24 ∧ n = 8 ∧ v = c.T) ∨ (q = 94 ∧ q' = 96 ∧ o = 32 ∧ n = 8 ∧ v = 0) ∨
    (q = 96 ∧ q' = 97 ∧ o = 60 ∧ n = 4 ∧ v = c.T - 1)

/-- **The words after `publish`'s store** at position `q`. -/
theorem words_pub {c : Ctx} {ps : PS} {a : Aux} {m : DataMem} (h : Words c ps a m) (hd : ps.d = .publish)
    {g : Ghost} (hpool : ∀ p, poolB p → g.own p = .shared) (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro)
    {q q' : Nat} {o : Int64} {n v : Nat} (hq : PubCase c q q' o n v) (hqa : a.qd = q) {xv : Int}
    (hx : wordIs (Mem.storeInt m (poolA o) n xv) o n v) :
    Words c ps { a with qd := q' } (Mem.storeInt m (poolA o) n xv) := by
  have hc0 := h.counter
  have hr0 := h.running
  have hfn := h.fn
  have hda := h.data
  have hn0 := h.n
  have hth := h.thr
  rw [hqa] at hc0 hr0 hfn hda hn0 hth
  rcases hq with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
  exact
    { lock := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.lock
      pub := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.pub
      sleeping := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.sleeping
      started := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.started
      panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.panic
      counter := by
        first
        | exact ite_set ⟨hd, by simp⟩ hx
        | exact ite_keep (and_congr_right fun _ ↦ by simp) (by decide) (by decide) (by decide) (by decide)
            (by decide) hc0
      running := by
        first
        | exact ite_set ⟨hd, by simp⟩ hx
        | exact ite_keep (and_congr_right fun _ ↦ by simp) (by decide) (by decide) (by decide) (by decide)
            (by decide) hr0
      fn := fun e ↦ by
        first
        | exact hx
        | exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
            (hfn ((or_congr_right (and_congr_right fun _ ↦ by simp)).mp e))
      data := fun e ↦ by
        first
        | exact hx
        | exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
            (hda ((or_congr_right (and_congr_right fun _ ↦ by simp)).mp e))
      n := fun e ↦ by
        first
        | exact hx
        | exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
            (hn0 ((or_congr_right (and_congr_right fun _ ↦ by simp)).mp e))
      thr := fun e ↦ by
        first
        | exact hx
        | exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
            (hth ((or_congr_right (and_congr_right fun _ ↦ by simp)).mp e))
      num := num_store (by decide) hpool hnum (by decide) h.num
      unpub := h.unpub }

/-- **After `publish`'s store** at position `q`: the step's frame and the relation at `q'`, one stuttering site
fewer. -/
theorem dpub_cont {c : Ctx} (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .publish) {q q' : Nat} {o : Int64} {n v : Nat}
    (hq : PubCase c q q' o n v) (hqa : a.qd = q) {t : Thread} (ht : x.1.1.threads c.i0 = some t)
    (hbj : x.2 c.i0 = false) (hst : t.status = dStatus ps.d) (hB : DBase c 0 1 (locOf x.1.1 x.1.2 c.i0 t))
    (hJ : dJob c false (locOf x.1.1 x.1.2 c.i0 t))
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv (q + 1) → DBase c 0 1 s → dJob c false s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .publish q', dW c, fun _ ↦ True⟩)
    {xv : Int} (hx : wordIs (Mem.storeInt x.1.1.mem (poolA o) n xv) o n v) :
    PoolStepA c.F c.m0 U x.2 x.1 (x.1.1.after c.i0 t ⟨{ t.cpu with dmem := Mem.storeInt x.1.1.mem (poolA o) n xv },
      Host.addrOf (c.kd + q + 1)⟩, gD x.1.2 c.i0) ∧
    ∃ m' f', I c ((x.1.1.after c.i0 t ⟨{ t.cpu with dmem := Mem.storeInt x.1.1.mem (poolA o) n xv },
      Host.addrOf (c.kd + q + 1)⟩, gD x.1.2 c.i0), x.2) m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨hn8, ho, hq34, hlt⟩ : n ≤ 8 ∧ o.toBitVec.toNat + n ≤ 65 ∧ q' ≠ 34 ∧
      stutD .publish q' < stutD .publish q := by
    rcases hq with ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ |
      ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ <;> decide
  have hloc : ∀ s1 : MachineState, s1.data.dmem = Mem.storeInt x.1.1.mem (poolA o) n xv →
      locOf (x.1.1.after c.i0 t s1) (gD x.1.2 c.i0) c.i0 { t with cpu := s1.data, pc := s1.pc } =
        locOf x.1.1 x.1.2 c.i0 { t with cpu := s1.data, pc := s1.pc } := fun s1 hs1 ↦
    locOf_congr _ (fun p hp ↦ by
      have : ¬ poolB p := fun hb ↦ by rw [h.ghost.pool p hb] at hp; cases hp
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
      show (s1.data.dmem).get? p = _
      rw [hs1]
      exact get_store_pool hn8 ho this) (fun _ ↦ Iff.rfl)
  have h' := h.dstore hc hinv ht hbj hn8 ho (s1 := ⟨{ t.cpu with dmem := Mem.storeInt x.1.1.mem (poolA o) n xv },
      Host.addrOf (c.kd + q + 1)⟩) rfl hph hq34 (by rw [hph]; rfl) (by rw [hph]; rfl) rfl rfl rfl rfl
    (words_pub h.words hph h.ghost.pool h.ghost.num hq hqa hx) hst
    (by
      rw [hloc _ rfl, hph]
      exact hseg _ (h.dMapL hc _) rfl
        ⟨hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩ ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩)
  refine ⟨poolStepA_site (fun p hp ↦ hU p (poolB_store hn8 ho (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) (h.roB hinv h'.ghost id) rfl
        h'.ghost.free,
    I_stut hinv h' ?_⟩
  unfold stut
  have hb : x.2 c.i0 = false := hbj
  simp only [hb, hqa, hph]
  exact Nat.add_lt_add_right hlt _

end

end X86.Conc.Rel
