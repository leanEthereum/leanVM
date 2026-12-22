module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailInv
public import ProverAsm.Commit.X64.RunLayers.Quad.Lanes
public meta import ProverAsm.Commit.X64.RunLayers.Quad.TailCuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: the tail's head (`c229`)

`w229s`'s and `w229n`'s leaves, `r = n - c` lanes left: with `r = 0` the group's end, the next
group's head `c193` or with every group done the return `c1431`; with `r < 4` the `memcpy` of row
`0`'s first half into the frame's buffer, on to `cL s 0`; with `r ≥ 4` the first whole load, `c269`
(`c476` without a source). Every other leaf is a panic or another count's path, refuted by the
readings `tB` (`unreached`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w229s := run code (jumpTable code) (cutsFor 486) (c229 true).i (c229 true).S
sym_walk w229n := run code (jumpTable code) (cutsFor 520) (c229 false).i (c229 false).S

/-- The leaves' writes: the frame. -/
def frL : List (Nat × Nat × Nat) := [(4, 0, 680)]

/-- The buffer `memcpy` writes. -/
def bufL : List (Nat × Nat × Nat) := [(4, 40, 72)]

/-- `8 min(r, 4)`, the bytes of row `0`'s first half `memcpy` copies. -/
def lenS : Sym := .bin .shl .W32 minR (.lit 3)

theorem e229_1431s : edgeOkF 18 [] (c229 true) c1431 13 w229s.S0 frL = true := by heavy_decide
theorem e229_193s : edgeOkF 18 σEnd (c229 true) c193 13 w229s.S0 frL = true := by heavy_decide
theorem e229_L0s : callOk2 σ229 [] [] (c229 true) (cL true 0) 13 w229s.S4 frL bufL [] = true := by
  heavy_decide
theorem e229_269s : edgeOkF 18 (σ269 true) (c229 true) (c269 true) 13 w229s.S6 frL = true := by
  heavy_decide
theorem e229_1431n : edgeOkF 18 [] (c229 false) c1431 13 w229n.S0 frL = true := by heavy_decide
theorem e229_193n : edgeOkF 18 σEnd (c229 false) c193 13 w229n.S0 frL = true := by heavy_decide
theorem e229_L0n : callOk2 σ229 [] [] (c229 false) (cL false 0) 13 w229n.S2 frL bufL [] = true := by
  heavy_decide
theorem e229_269n : edgeOkF 18 (σ269 false) (c229 false) (c269 false) 13 w229n.S3 frL = true := by
  heavy_decide

theorem v229_1431 (s : Bool) : ((c229 s).dirty ++ frL).all (covered [] [] (c229 s) c1431) = true := by
  cases s <;> decide
theorem v229_193 (s : Bool) : ((c229 s).dirty ++ frL).all (covered σEnd [] (c229 s) c193) = true := by
  cases s <;> decide
theorem v229_L0 (s : Bool) :
    ((c229 s).dirty ++ frL ++ bufL).all (covered σ229 (exOf [] []) (c229 s) (cL s 0)) = true := by
  cases s <;> decide
theorem v229_269 (s : Bool) :
    ((c229 s).dirty ++ frL).all (covered (σ269 s) [] (c229 s) (c269 s)) = true := by
  cases s <;> decide

/-- The `memcpy` leaves' registers and zeroed buffer. -/
theorem r229s : w229s.S4.reg .rsp = some (.ptr 4 0) ∧ w229s.S4.reg .rdi = some (.ptr 4 40) ∧
    w229s.S4.reg .rsi = some (a8 46) ∧ w229s.S4.reg .rdx = some lenS := by decide
theorem r229n : w229n.S2.reg .rsp = some (.ptr 4 0) ∧ w229n.S2.reg .rdi = some (.ptr 4 40) ∧
    w229n.S2.reg .rsi = some (a8 42) ∧ w229n.S2.reg .rdx = some lenS := by decide
theorem z229s : ∀ t < 4, ∀ u < 8, findWrite 4 (40 + 8 * t + u) w229s.S4.mem = some (.lit 0, u) := by
  decide
theorem z229n : ∀ t < 4, ∀ u < 8, findWrite 4 (40 + 8 * t + u) w229n.S2.mem = some (.lit 0, u) := by
  decide

/-- The end leaf's frame words: the next group's source rows. -/
theorem k229s : ∀ j < 3, ∀ u < 8,
    findWrite 4 (592 + 8 * j + u) (w229s.S0.mem ++ w229s.S0.known) = some (.var (72 + j), u) := by
  decide

/-- The tail's ghosts, read for every count. -/
theorem rd229 (s : Bool) :
    (List.range 8).all (fun r => readsOk (tB s r) (tA s r) (nzOf s) σ229 tD) = true := by
  cases s <;> decide
theorem rd269 (s : Bool) :
    (List.range 8).all (fun r => readsOk (tB s r) (tA s r) (nzOf s) (σ269 s) tD) = true := by
  cases s <;> decide

/-- `memcpy`'s length: `8 r` with `r < 4`. -/
theorem len229 (s : Bool) : ∀ r ∈ [1, 2, 3], affS (tB s r) (nzOf s) lenS = some (false, 8 * r) := by
  cases s <;> decide

/-- The keys of the head's edges: the chunks', the tail's. -/
theorem σ229_keys : ∀ q ∈ σ229, 64 ≤ q.1 ∧ (q.1 < 72 ∨ 75 ≤ q.1) := by decide
theorem σ269_keys (s : Bool) : ∀ q ∈ σ269 s, 64 ≤ q.1 ∧ (q.1 < 72 ∨ 75 ≤ q.1) := by
  cases s <;> decide

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The cuts `c229`'s walk reaches, below the measure `M`. -/
def After229 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (M : Nat)
    (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c1431 (P1431 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c193 (P193 S a m0) g st ∧ grpM a g 0 < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c269 s) (P269 S a m0 s) g st ∧ μT 6 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (cL s 0) (PL S a m0 s 0) g st ∧ μT 7 a g < M)

/-- **The tail's facts under a head's edge** `σ`, which sets the tail's ghosts and the chunks'. -/
theorem tailG_229 (h : QuadPre S a m0) {s : Bool} {E : Env} {g : Nat → BitVec 64} {d : MachineData}
    (hE : E.vars = g) {i c : Nat} (hq : QL S a m0 g d) (hi : i < a.q) (hc : c ≤ a.n)
    (hnc : a.n < c + 8) (hL : LaneG a g s i c) (hv : Reads (tB s (a.n - c)) c g)
    (hnz : s = true → g 46 ≠ 0) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, 64 ≤ q.1 ∧ (q.1 < 72 ∨ 75 ≤ q.1))
    (hrd : readsOk (tB s (a.n - c)) (tA s (a.n - c)) (nzOf s) σ tD = true) {d' : MachineData}
    (hb : QuadBase S a m0 d') : TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j, j < 64 ∨ (72 ≤ j ∧ j < 75) → gOf σ E j = g j := fun j hj =>
    (gOf_not_mem fun q hq he => by have := hk q hq; omega).trans (congrFun hE j)
  subst hE
  exact ⟨hq.of_low hb (fun j hj => hkeep j (by omega)) (hkeep 55 (by omega)) (hkeep 56 (by omega)),
    hi, hc, hnc, hL.of_eq hkeep,
    reads_gOf (fun _ _ h => tA_dom h) hrd hv (nzOf_ok hnz) (tail_c32 h hi hc)⟩

set_option maxHeartbeats 1000000 in
/-- **The tail's head**: the group's end, or the loads by `memcpy` (`r < 4`) or whole (`r ≥ 4`). -/
theorem c229_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c229 s) (P229 S a m0 s) g st) :
    Eventually (step1 Host.exe) (After229 k S a m0 s (μLane 5 a g)) st := by
  obtain ⟨hq, i, hi, c, hcn, hnc, hL, hrows⟩ := hA.p
  obtain ⟨⟨hb0, hG⟩, -, h55, h56, hn0⟩ := id hq
  obtain ⟨h41, h42, h43, h44, h45, h58, -⟩ := id hL
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hqw : a.q < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hc32 := tail_c32 h hi hcn
  have hR := rs13_R (B := (c229 s).toCut) rfl hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  let E := (c229 s).envAt k g st.data
  have hR4 : E.regions[4]? = some (fBase 680 m0, 680) := by
    show ((c229 s).regions g)[4]? = _
    rw [hR]
    rfl
  have hRE : E.regions = R13 a m0 ++ [] := hR.trans (List.append_nil _).symm
  have hscr := frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hdir : ∀ x, InLim E (c229 s).dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => .inr (frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := (c229 s).dirty)
      (by cases s <;> decide) x hx)
  have hr8 : a.n - c < 8 := by omega
  have hv : Reads (tB s (a.n - c)) c g := reads_tB hr8 (by rw [h56]; congr 1; omega) h58
    fun hs => by subst hs; exact hL.src_false.2.1
  have hnz : s = true → g 46 ≠ 0 := fun hs => by
    subst hs
    obtain ⟨p, len, hs, h46, -⟩ := hL.src_true
    rw [h46]
    exact srow_ne h hs hi (by simp) hn0
  -- the group's end: `r = 0`
  have he1 : ∀ b : Bool, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1)) (g 55) = b →
      (i + 1 = a.q ↔ b = true) := fun b hb => by
    rw [eq64, add64, h41, h55, ← BitVec.ofNat_add, Sym.ofNat_beq (by omega) hqw] at hb
    subst hb
    simp
  have hend : a.n - c = 0 → a.shape.Rows m0.dmem st.data.dmem i a.n := fun h0 => by
    rw [show a.n = c by omega]
    exact hrows
  have to1431 : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + c1431.i) → edgeOkF 18 [] (c229 s) c1431 13 Sy frL = true →
      a.n - c = 0 → i + 1 = a.q → Eventually (step1 Host.exe) (After229 k S a m0 s (μLane 5 a g)) st' :=
    fun hm hpc hok h0 hl => .done _ (.inl (tail_1431 h hS hA hq hl hm hpc hok (fun x hx => .inr (hscr x hx))
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) (v229_1431 s) hx))
      (rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr (hend h0))))
  have to193 : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + c193.i) → edgeOkF 18 σEnd (c229 s) c193 13 Sy frL = true →
      (s = true → ∀ j < 3, ∀ u < 8,
        findWrite 4 (592 + 8 * j + u) (Sy.mem ++ Sy.known) = some (.var (72 + j), u)) →
      a.n - c = 0 → i + 1 ≠ a.q → Eventually (step1 Host.exe) (After229 k S a m0 s (μLane 5 a g)) st' :=
    fun hm hpc hok hsw h0 hl => by
      obtain ⟨g', hA', e41⟩ := tail_193 h hS hA hq hL (by omega) hR4 hm hpc hok
        (fun x hx => .inr (hscr x hx))
        (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) (v229_193 s) hx)) hsw
        (rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr (hend h0))
      exact .done _ (.inr (.inl ⟨g', hA', grpM_next h41 e41 hi hqw _ _⟩))
  -- `r ≥ 4`: the first whole load
  have to269 : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + (c269 s).i) →
      edgeOkF 18 (σ269 s) (c229 s) (c269 s) 13 Sy frL = true → 4 ≤ a.n - c →
      Eventually (step1 Host.exe) (After229 k S a m0 s (μLane 5 a g)) st' := fun {Sy st'} hm hpc hok h4 => by
    let g' := gOf (σ269 s) E
    have hlow : ∀ j < 64, g' j = g j := fun j hj =>
      gOf_not_mem fun q hq he => by have := (σ269_keys s) q hq; omega
    have hch : ChunkG a g' i c := fun r hr => by
      have he : g' (64 + r) = (a8 (42 + r)).eval E := by
        show (sv (σ269 s) (64 + r)).eval E = _
        rw [show sv (σ269 s) (64 + r) = a8 (42 + r) by cases s <;> interval_cases r <;> rfl]
      rw [he, a8_eval (c := c) rfl h58]
      interval_cases r
      exacts [congrArg (· + _) h42, congrArg (· + _) h43, congrArg (· + _) h44, congrArg (· + _) h45]
    have hsrc : s = true → SrcG a g' i c := fun hs => by
      subst hs
      obtain ⟨p, len, hs, h46, -, h61, h62, h63, -⟩ := hL.src_true
      refine ⟨p, len, hs, fun r hr => ?_⟩
      have hb : g' (68 + r) = (a8 ([46, 61, 62, 63].getD r 0)).eval E := by
        show (sv (σ269 true) (68 + r)).eval E = _
        rw [show sv (σ269 true) (68 + r) = a8 ([46, 61, 62, 63].getD r 0) by interval_cases r <;> rfl]
      rw [hb, a8_eval (c := c) rfl h58]
      interval_cases r
      exacts [congrArg (· + _) h46, congrArg (· + _) h61, congrArg (· + _) h62, congrArg (· + _) h63]
    have hL' : LaneG a g' s i c := hL.of_eq fun j hj =>
      gOf_not_mem fun q hq he => by have := (σ269_keys s) q hq; omega
    have hBrs : (c269 s).rs = rs13 ++ ldX s := ldRs_eq s
    obtain ⟨g'', hA'', e41⟩ := Lone.At2.split (to_lp h hS hA hb0 hG hm hpc hok
      (Q := fun g' d => P269 S a m0 s g' d ∧ g' 41 = g 41)
      (fun x hx => .inr (hscr x hx))
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) (v229_269 s) hx))
      hBrs rfl (ldAl_eq s) (fun j hj => hlow j (by omega)) fun hb' _ hR' =>
        ⟨fresh_ld h hS (hA.kept.trans (hm.kept_ro hA.wf)) hBrs hR' (by cases s <;> decide) rfl rfl hi
          (by omega) hch hsrc, al_ld hBrs hL' hch hsrc,
          ⟨⟨i, c, tailG_229 h rfl hq hi hcn hnc hL hv hnz (σ269_keys s)
              (List.all_eq_true.mp (rd269 s) _ (List.mem_range.mpr hr8)) hb',
            by omega, hch, hsrc, rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows⟩,
          hlow 41 (by omega)⟩⟩)
    exact .done _ (.inr (.inr (.inl ⟨g'', hA'', μT_lt e41 h58 hnw hcn (by decide) (by decide)⟩)))
  -- `r < 4`: the `memcpy` of row `0`'s first half
  have toL0 : ∀ {Sy : SState} {st1 : MachineState} {b i0 : Nat}, Match E Sy st1.data →
      Stop.Ok E k st1 (.call "memcpy" i0) → (cL s 0).i = i0 →
      callOk2 σ229 [] [] (c229 s) (cL s 0) 13 Sy frL bufL [] = true →
      Sy.reg .rsp = some (.ptr 4 0) → Sy.reg .rdi = some (.ptr 4 40) → Sy.reg .rsi = some (a8 b) →
      Sy.reg .rdx = some lenS →
      (∀ t < 4, ∀ u < 8, findWrite 4 (40 + 8 * t + u) Sy.mem = some (.lit 0, u)) →
      g b = inRow a 0 i → a.n - c ∈ [1, 2, 3] →
      Eventually (step1 Host.exe) (After229 k S a m0 s (μLane 5 a g)) st1 :=
    fun {Sy st1 b i0} hm hpc hBi hok hrsp hrdi hrsi hrdx hzw hb hrR => by
      have hr3 : 0 < a.n - c ∧ a.n - c < 4 := by simp at hrR; omega
      have hlow : ∀ d2 : MachineData, ∀ j < 29, gC σ229 [] [] E d2 j = g j := fun d2 j hj =>
        show gOf σ229 E j = g j from gOf_below hj (by decide)
      refine (ld_call hmc hSm h hS hA hb0 (by rw [hR]; rfl)
        (fun r b n hr i hi hx => R_outB h hS R13_ok (by rw [← hR]; exact hr) hi (.inl hx)) hdir hm hpc
        hBi hok hscr (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) (v229_L0 s) hx))
        (fun d2 hb2 => b13_facts h hS hA rfl rfl rfl (hlow d2) hG hb2) hrsp hrdi hrsi hrdx hzw
        (Q := fun g' d => PL S a m0 s 0 g' d ∧ g' 41 = g 41)
        (j := 0) (l := c) (r := a.n - c) hi (by decide) hrows le_rfl hr3.1 (by omega) (by omega)
        (by rw [a8_eval (c := c) rfl h58]; exact congrArg (· + _) hb)
        ((aff_eval hv (nzOf_ok hnz) hc32 (len229 s _ hrR)).trans (by simp [Aff.val]))
        fun d2 hb2 hrows2 hbuf => ⟨⟨i, c, tailG_229 h rfl hq hi hcn hnc hL hv hnz
          σ229_keys
          (List.all_eq_true.mp (rd229 s) _ (List.mem_range.mpr hr8)) hb2,
          fun _ => ⟨by omega, by omega⟩, fun h1 => absurd h1 (by decide), hrows2,
          fun e he => by simp [halfL] at he,
          fun t ht htn => by
            simp only [Nat.zero_mod, Nat.mul_zero, Nat.add_zero, Nat.zero_div] at htn ⊢
            exact hbuf t (by omega)⟩,
          show gOf σ229 E 41 = g 41 from gOf_below (m := 64) (by decide) (by decide)⟩).mono
        fun st2 hs2 => .inr (.inr (.inr (by
          obtain ⟨g'', hA'', e41⟩ := Lone.At2.split hs2
          exact ⟨g'', hA'', μT_lt e41 h58 hnw hcn (by decide) (by decide)⟩)))
  have dead : ∀ {cs : List (SBool × Bool)},
      (List.range 8).all (fun r => Refutes (tB s r) (nzOf s) cs) = true → ¬CondsOk E cs :=
    fun hd => unreached (A := fun s r => tB s r) hd (List.mem_range.mpr hr8) hv hnz hc32
  have live : ∀ {cs : List (SBool × Bool)} (R : List Nat),
      ((List.range 8).filter (fun x => !R.contains x)).all (fun r => Refutes (tB s r) (nzOf s) cs) =
        true → CondsOk E cs → a.n - c ∈ R :=
    fun R hd hcs => live_of (A := fun s r => tB s r) hd hr8 hv hnz hc32 hcs
  cases s with
  | true =>
    obtain ⟨rrsp, rrdi, rrsi, rrdx⟩ := r229s
    obtain ⟨p, len, hs, h46, -⟩ := hL.src_true
    refine At2.walk hp hA (cuts := cutsFor 486) (jt := jumpTable code) w229s
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)), fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)),
      fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)), fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)),
      fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)), fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)),
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
    · have h0 := live [0] (by heavy_decide) hc
      exact to1431 hm hpc e229_1431s (by simpa using h0) ((he1 _ hc.1).mpr rfl)
    · have h0 := live [0] (by heavy_decide) hc
      exact to193 hm hpc e229_193s (fun _ => k229s) (by simpa using h0)
        fun he => absurd ((he1 _ hc.1).mp he) (by decide)
    · exact toL0 hm hpc rfl e229_L0s rrsp rrdi rrsi rrdx z229s
        (by unfold inRow; rw [hs]; exact h46) (live [1, 2, 3] (by heavy_decide) hc)
    · have h4 := live [4, 5, 6, 7] (by heavy_decide) hc
      exact to269 hm hpc e229_269s (by simp at h4; omega)
  | false =>
    obtain ⟨rrsp, rrdi, rrsi, rrdx⟩ := r229n
    obtain ⟨hs, -⟩ := hL.src_false
    refine At2.walk hp hA (cuts := cutsFor 520) (jt := jumpTable code) w229n
      ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)), fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)),
      fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)), fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)),
      fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)), fun st' ⟨_, hc, _⟩ => absurd hc (dead (by heavy_decide)),
      trivial⟩
    · have h0 := live [0] (by heavy_decide) hc
      exact to1431 hm hpc e229_1431n (by simpa using h0) ((he1 _ hc.1).mpr rfl)
    · have h0 := live [0] (by heavy_decide) hc
      exact to193 hm hpc e229_193n (fun h => absurd h (by decide)) (by simpa using h0)
        fun he => absurd ((he1 _ hc.1).mp he) (by decide)
    · exact toL0 hm hpc rfl e229_L0n rrsp rrdi rrsi rrdx z229n
        (by unfold inRow; rw [hs]; exact h42) (live [1, 2, 3] (by heavy_decide) hc)
    · have h4 := live [4, 5, 6, 7] (by heavy_decide) hc
      exact to269 hm hpc e229_269n (by simp at h4; omega)

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
