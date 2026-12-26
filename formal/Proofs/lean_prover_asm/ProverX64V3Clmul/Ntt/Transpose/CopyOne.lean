module

public import ProverX64V3Clmul.Ntt.Transpose.CopyCall
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the copy out by one `memcpy`

`P30`: at the tile's end (`c30`), the whole tile in the output. `to_copy`: the copy out's facts
(`PC`, none of the tile copied yet) at `c306` with the tile in the heap part (`Hd`). `copy_edge`: an
edge of the copy out. `c23_step`: without `stream`, one `memcpy` of the whole tile (`c23` to
`c30`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **At the tile's end** (`c30`): tile `t` (ghost `30`) in the output. -/
def P30 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC x g d (8 * x.c.chunk)

end

public section

section
variable [Kraken.Labels] {x : Ctx}

/-- The tile and the scratch's lines are apart. -/
theorem tile_apart_lines (hx : Ok x) {t : Nat} (hlo : (reg x.m0 .rsi).toNat ≤ t)
    (ht : t < (reg x.m0 .rdx).toNat) {σ : RtState} {l : BitVec 64 × Nat} (hR : RtFacts x σ l)
    (hl : 0 < l.2) : Apart (x.c.outAddr t 0) (8 * x.c.chunk) l.1 (64 * l.2) :=
  apart_of_ne (by have := hx.chunk_pos; omega) (by omega) fun i hi j hj he ↦
    (outByte_off hx (OutTile.out hx hlo ht (inRange_self hi))).2.1
      (he ▸ hR.2.1 0 hx.tlsT _ (by rw [lines0_zero]; exact inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)))

/-- **The tile's bytes fit below `2^64`**: the tile and the lines, as many bytes or more, are apart. -/
theorem PC.chunk8 (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} {o : Nat} (h : PC x g d o) :
    8 * x.c.chunk < 2 ^ 64 := by
  obtain ⟨⟨-, -, hlo, hhi, -⟩, l, len, hIn, hle, -⟩ := h
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlen : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hc := hx.chunk_pos
  have ha := tile_apart_lines hx hlo hhi hR (by omega)
  have := (x.c.outAddr (g 30).toNat 0).isLt
  unfold Apart at ha
  omega

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **An edge of the copy out**: writes in the outer memory, unmapped memory or tile `t`, ghost
`30` kept. -/
theorem copy_edge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hd x) A P g st (rtRel x.Rel)) {S : SState}
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B p S lim = true) (hcov : A.dirty.all (covered σ [] A B) = true)
    (e30 : gOf σ (A.envAt k g st.data) 30 = g 30)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → x.Out a ∨ Unm x.m0 a ∨ OutTile x (g 30).toNat a)
    (hfr : Fresh2 x.m0 st'.data x.Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 176 x.Out (Hd x) B P' (gOf σ (A.envAt k g st.data)) st' (rtRel x.Rel) := by
  refine hA.next_out hm hpc hok hfr hal hbd (fun a h ↦ ?_) hP
  unfold Hd OutTile Hh at *
  rw [e30]
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov h)
    · rcases hlim a h with h | h | h
      · exact .inr (.inr h)
      · exact .inr (.inl (.inl (.inr h)))
      · exact .inr (.inl (.inr h))
  · exact .inr (.inl h)

/-- **The copy out's start**: at `c306`, with the tile in the heap part and none of it copied. -/
theorem to_copy {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c306 (P306 x) g st (rtRel x.Rel)) :
    At2 k x.m0 176 x.Out (Hd x) c306 (fun g d ↦ PC x g d 0) g st (rtRel x.Rel) := by
  obtain ⟨hTS, l, len, hIn, hle, e54, hfill⟩ := hA.p
  exact hA.reOut (fun a h ↦ h.imp .inl id) hA.outer (fun _ _ h ↦ h)
    ⟨hTS, l, len, hIn, hle, e54, hfill, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- The facts at the copy out stay under a walk that writes on the call's stack only. -/
theorem PC.frame (hx : Ok x) {c : Cut2} (h0 : c.rs[0]? = some (17, 184)) {g : Nat → BitVec 64}
    {d d' : MachineData} {o : Nat} (h : PC x g d o) (ho : o ≤ 8 * x.c.chunk) (hk : Kept d.dmem d'.dmem)
    {hi : Nat} (hhi : hi ≤ 176) (hs : SameOutside d.dmem d'.dmem (InLim (c.envAt k g d) [(0, 0, hi)]))
    (hdf : d'.df = d.df) (e17 : g 17 = x.fb) : PC x g d' o :=
  h.transOut hx ho hk hs (fun a ha ↦ .inl (hx.frameLim h0 e17 hhi ha).1)
    (fun j h1 h2 ↦ absurd h2 (by omega)) hdf

/-- **Without `stream`**: from `c306` to `.L…_2` (`c23`). -/
theorem c306_c23 (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) c306 (fun g d ↦ PC x g d 0) g st (rtRel x.Rel)) {st' : MachineState}
    (hm : Match (c306.envAt k g st.data) w306.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + c23.i)) :
    At2 k x.m0 176 x.Out (Hd x) c23 (fun g d ↦ PC x g d 0) (gOf [] (c306.envAt k g st.data)) st' (rtRel x.Rel) := by
  have hP := hA.p
  obtain ⟨⟨hHG, hVG, -⟩, -⟩ := id hP
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w306.S0 [] = true := by
    have := w306_0
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have hP' : PC x g st'.data 0 := hP.transOut hx (Nat.zero_le _) hk (hm.sameOutside_within hA.wf hwi)
    (fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil)
    (fun j h1 h2 ↦ absurd h2 (by omega)) hm.df
  exact copy_edge hA hm hpc w306_0 w306_0_cov rfl (fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil)
    (fresh2_none (by decide))
    (fun q hq ↦ aliasesV_eval (c := c23) hx rfl hHG hVG hP'.1.2.2.2.2.2.1 q
      (by rw [show c23.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ by simp [c23, base] at hq) hP'

/-- **One `memcpy` of the tile** (`c23` to `c30`). -/
theorem c23_step (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hd x) c23 (fun g d ↦ PC x g d 0) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hd x) c30 (P30 x) g' st' (rtRel x.Rel)) st := by
  refine At2.walk hp hA w23 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hP := hA.p
  obtain ⟨⟨hHG, hVG, -⟩, -⟩ := id hP
  let env := c23.envAt k g st.data
  have h8 := hP.chunk8 hx
  have hok := w23_0
  have hwi : writesWithin w23.S0 [(0, 0, 8)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have e17 := g17_eq hA
  have hP1 : PC x g st1.data 0 := hP.frame hx (c := c23) rfl (Nat.zero_le _) (hm.kept_ro hA.wf) (by decide)
    (hm.sameOutside_within hA.wf hwi) hm.df e17
  have hrsp : rspOf st1.data = x.fb := (hm.regs .rsp _ w23_regs.1).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 17) (n := 184) rfl, e17,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  refine copy_call hx hcpy hA hm hpc hok rfl rfl rfl (fun _ ↦ rfl) (o := 0) (n := 8 * x.c.chunk)
    (by omega) hrsp ?_ ?_ ?_ hP1 (fun r b m hb i hi ↦ ⟨?_, fun h ↦ absurd h List.not_mem_nil⟩)
    (fun d a h ↦ (covered_cov (gC_gok _ [] [] env d) w23_cov (H' := Hd x (gC [] [] [] env d))
      (fun a h ↦ h) a h).imp id .inl)
    (fun d hmo q hq ↦ aliasesV_eval (c := c30) hx rfl hHG hVG hmo q
      (by rw [show c30.aliases = aliasesV from rfl] at hq; exact hq))
    (fun d h ↦ by rw [Nat.zero_add] at h; exact h)
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ w23_regs.2.1, BitVec.add_zero]
    exact hVG.2.2.2.2.2.2.2.2
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ w23_regs.2.2.1, BitVec.add_zero]
    rfl
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ w23_regs.2.2.2, shl3_eval (env := env) (v := .var 43) (i := x.c.chunk) hVG.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h8]
  · have hr : r < 14 := by
      refine Nat.lt_of_not_le fun hc ↦ ?_
      have h' : (c23.regions g)[r]? = some (b, m) := hb
      rw [Cut.regions_get, List.getElem?_eq_none (by show 14 ≤ r; exact hc)] at h'
      cases h'
    rw [BitVec.add_zero]
    exact fun h ↦ regV_notOut hx (c := c23) rfl hHG hVG e17 (hA.fixed.regs .rdi) e18 e19 hr hb i hi
      (InRange.mono h (Nat.le_refl _) |> fun h ↦ OutTile.out hx hP.1.2.2.1 hP.1.2.2.2.1 h)

end

end

end ProverX64V3Clmul.Ntt.Transpose
