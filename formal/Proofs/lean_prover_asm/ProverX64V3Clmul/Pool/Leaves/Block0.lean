module

public import ProverX64V3Clmul.Pool.Leaves.Chunks
public import ProverX64V3Clmul.Pool.Leaves.BlockModel
public import Elf.X64.Sym.Cfg.At2Reach

/-!
# `build_leaves`' trampoline: a block's steps, in general

- `gC_nil`, `gC_res`, `gC_var`, `gC_some`: the ghosts after a call;
- `Ok.blockIn`: a block cut's regions are the frame, `memcpy`'s GOT slot or input bytes, so data
  memory at the entry (`Ok.blockMapped`);
- `blockAl_ok`, `ccut_bounds`: a block cut's aliases and bounds, from the ghosts' meanings and
  what the job reads;
- `frameCall`: `At2.callS` for a call between frame cuts whose callee changes the frame's
  `clim`, the outer memory and what was not data memory;
- `RtNow.noGift`: a call into the runtime that gives it nothing keeps `Rt`;
- `Ok.rtPreF`, `Ok.calleeOut`: the runtime's precondition and the callee's stack at a call from
  RSP the frame's base;
- `At2.stay`: a block cut reached by a run that writes only the output (a loop's), its template
  re-established;
- `LvCopy.start`, `LvCopy.step`: a copy into the output, part by part.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of)

@[expose] public section

/-- A symbol of ghosts, regions' bases, labels and literals only. -/
def pureS : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => pureS a && pureS b
  | .un _ _ a => pureS a
  | _ => false

end

public section

/-! ## The ghosts after a call -/

theorem gC_nil [Kraken.Labels] (σ : List (Nat × Sym)) (env : Env) (d : MachineData) :
    gC σ [] [] env d = gOf σ env := funext fun _ ↦ rfl

theorem gC_res [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env}
    {d : MachineData} {j : Nat} {r : Reg64} (h : res.find? (fun q ↦ q.2 == j) = some (r, j)) :
    gC σ res [] env d j = d.regs.get64 r := by
  unfold gC; rw [h]

theorem gC_var [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env}
    {d : MachineData} {j : Nat} (h1 : res.find? (fun q ↦ q.2 == j) = none) (h2 : σ.lookup j = none) :
    gC σ res [] env d j = env.vars j := by
  unfold gC; rw [h1]; simp [sv, h2, Sym.eval]

theorem gC_some [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env}
    {d : MachineData} {j : Nat} {e : Sym} (h1 : res.find? (fun q ↦ q.2 == j) = none)
    (h2 : σ.lookup j = some e) : gC σ res [] env d j = e.eval env := by
  unfold gC; rw [h1]; simp [sv, h2]

theorem call_fixed {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {A B : Cut2} {p : Nat}
    {S : SState} {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ res [] A B p S lim clim [] = true) :
    σ.all (fun q ↦ decide (18 ≤ q.1)) = true ∧ res.all (fun q ↦ decide (18 ≤ q.2)) = true := by
  simp only [callOk2, Bool.and_eq_true] at hok
  refine ⟨hok.1.1.1.1.1.1.1.1.1.1.1, ?_⟩
  have := hok.1.1.1.1.1.1.1.1.1.1.2
  simp only [exOf, List.map_nil, List.append_nil, List.all_map] at this
  exact this

theorem gC_low [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env}
    {d : MachineData} (hσ : σ.all (fun q ↦ decide (18 ≤ q.1)) = true)
    (hr : res.all (fun q ↦ decide (18 ≤ q.2)) = true) {j : Nat} (hj : j < 18) :
    gC σ res [] env d j = env.vars j := by
  refine gC_var (List.find?_eq_none.mpr fun q hq he ↦ ?_) ?_
  · have := List.all_eq_true.mp hr q hq
    simp only [beq_iff_eq, decide_eq_true_eq] at he this
    omega
  · cases hl : σ.lookup j with
    | none => rfl
    | some v =>
      have := List.all_eq_true.mp hσ _ (mem_of_lookup hl)
      simp only [decide_eq_true_eq] at this
      omega

/-! ## A block cut's regions -/

theorem rsB_eq : rsB = [(17, fsz + 8), (5, 8), (18, 8), (19, 24), (20, 32), (81, 16), (23, 24), (82, 16),
    (83, 16), (27, 72), (30, 16), (85, 32)] := rfl

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A block cut's region bytes**: the frame's, `memcpy`'s GOT slot's, or input bytes. -/
theorem Ok.blockIn (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rsB) (hl : c.labels = labsAt) {ci j : Nat}
    (hC : BlockCtx x g ci j) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) :
    (r = 0 ∧ b = x.fb ∧ i < fsz + 8) ∨ (b = gotAddr "memcpy" ∧ i < 8) ∨ x.y.inputs (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, -, f23⟩, ⟨-, -, f82, -, f83, f27, -⟩, -, ⟨hgrp, f30, -, -⟩,
    ⟨hj, -, f85, -⟩⟩ := hC
  have h17 : g 17 = x.fb := g17_of hA
  have h5 : g 5 = x.y.data := (hA.fixed.regs .rdi).trans hx.rdi
  have h18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels (gotLabel "memcpy") 2 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [show (c.envAt k g st.data).base 2 = g 18 by
      show (((c.regions g)[2]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hrs]; rfl] at this
  have h19 : g 19 = addrOf oneL := by
    have := hA.m.labels oneL 3 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [show (c.envAt k g st.data).base 3 = g 19 by
      show (((c.regions g)[3]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hrs]; rfl] at this
  have htl : (g 22).toNat < x.y.tasks.length := by have := hx.stopLe; omega
  rw [Cut.regions_get, hrs] at hb
  obtain ⟨⟨jj, nn⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hgl := grpOf_eq hgrp
  have hlt : r < rsB.length := (List.getElem?_eq_some_iff.mp hq).1
  rw [show rsB.length = 12 from rfl] at hlt
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨
    r = 10 ∨ r = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[0]? = some (17, fsz + 8))))
    exact .inl ⟨rfl, h17, hi⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[1]? = some (5, 8))))
    exact .inr (.inr (by rw [h5]; exact hx.dataIn hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[2]? = some (18, 8))))
    exact .inr (.inl ⟨h18, hi⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[3]? = some (19, 24))))
    exact .inr (.inr (by rw [h19]; exact hx.oneIn hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[4]? = some (20, 32))))
    exact .inr (.inr (by rw [f20]; exact hx.rgC i hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[5]? = some (81, 16))))
    exact .inr (.inr (by rw [f81]; exact hx.rgTv i hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[6]? = some (23, 24))))
    exact .inr (.inr (by rw [f23]; exact hx.rgTask htl i hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[7]? = some (82, 16))))
    exact .inr (.inr (by rw [f82]; exact hx.rgGv i hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[8]? = some (83, 16))))
    exact .inr (.inr (by rw [f83]; exact hx.rgCv i hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[9]? = some (27, 72))))
    exact .inr (.inr (by rw [f27]; exact hx.rgPv i hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[10]? = some (30, 16))))
    exact .inr (.inr (by rw [f30]; exact hx.rgGrp hgrp i hi))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans (rfl : rsB[11]? = some (85, 32))))
    exact .inr (.inr (by rw [f85]; exact hx.rgBlk hgrp (by rw [← hgl]; exact hj) i hi))

/-- **A block cut's region bytes were data memory at the entry**, off the runtime then. -/
theorem Ok.blockMapped (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rsB) (hl : c.labels = labsAt) {ci j : Nat}
    (hC : BlockCtx x g ci j) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) : ¬ Unm x.m0 (b + BitVec.ofNat 64 i) ∧ ¬ x.σ0.own (b + BitVec.ofNat 64 i) := by
  have hn : ∀ a, (x.m0.dmem.get? a).isSome → ¬ Unm x.m0 a := fun a h hu ↦ by
    unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at h; cases h
  rcases hx.blockIn hA hrs hl hC hb hi with ⟨-, rfl, hi'⟩ | ⟨rfl, hi'⟩ | hin
  · have := (hx.frameByte hi').2
    exact ⟨hn _ (hx.stackMapped this), (hx.stackOff this).1⟩
  · have hg := hx.rtAt.2.2.1 _ memcpy_mem
    exact ⟨hn _ (hg.1.1 i hi'), hg.2.2 i hi'⟩
  · exact ⟨hn _ (hx.inputOff hin).1, (hx.inputOff hin).2.2.1.1⟩

end

/-! ## A block cut's aliases and bounds -/

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A block cut's aliases.** -/
theorem blockAl_ok {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} {d : MachineData} {ci j : Nat}
    (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem) :
    ∀ q ∈ blockAl, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨hB, hT, hCk, -, ⟨-, f30, -, -⟩, ⟨-, f31, f85, -⟩⟩ := hC
  have b : ∀ r < 12, ∀ j n, rsB[r]? = some (j, n) → (c.envAt k g d).base r = g j :=
    fun r _ j n h ↦ base_of (by rw [hrs]; exact h)
  intro q hq
  simp only [blockAl, grpAl, List.mem_append, List.mem_singleton] at hq
  rcases hq with (hq | rfl) | rfl
  · exact chunkAl_ok (c := c) (fun r hr ↦ by rw [hrs]; interval_cases r <;> rfl) hB hT hCk hr q hq
  · rw [b 10 (by decide) 30 16 rfl, f30]
    show BinOp.apply .add .W64 ((Sym.load 7 0 8).eval _) _ = _
    rw [load_usize (by rw [b 7 (by decide) 82 16 rfl, hCk.2.2.1, BitVec.add_zero]; exact R.gp hr),
      ofNat_toNat']
    show BinOp.apply .add .W64 x.y.gp (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 24)
      (BinOp.apply .mul .W64 (g 24) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hCk.1, m24_eval, off_m8]; rfl
  · show g 31 = _
    rw [b 11 (by decide) 85 32 rfl, f31, f85, ProverAsm.Statement.Commit.off,
      ProverAsm.Statement.Commit.off, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      show (24#64 : BitVec 64) + BitVec.ofInt 64 (-24) = 0 by decide]
    exact congrArg _ (BitVec.add_zero _).symm

/-- The block's side, from what the job reads. -/
theorem side_eval {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} {d : MachineData} {ci j : Nat}
    (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem) :
    sideS.eval (c.envAt k g d) = BitVec.ofNat 64 (blkOf x.y (g 22).toNat j).side := by
  obtain ⟨-, -, -, -, ⟨hgrp, -, -, -⟩, ⟨hj, -, f85, -⟩⟩ := hC
  have hgl := grpOf_eq hgrp
  have hb := ((R.group hr hgrp).2.2.2 j (by rw [← hgl]; exact hj)).2.1
  have e : blkOf x.y (g 22).toNat j = x.y.groups[(task x.y (g 22).toNat).1][j]'(by rw [← hgl]; exact hj) := by
    rw [blkOf_eq hj]; exact List.getElem_of_eq hgl _
  rw [e]
  refine load_usize ?_
  rw [base_of (by rw [hrs]; rfl : c.rs[11]? = some (85, 32)), f85, BitVec.add_zero]
  rw [off_off] at hb
  exact hb

end

/-! ## A call between frame cuts -/

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A call between frame cuts**: the callee's contract, which may stop, changing memory only in
the frame's ranges `clim`, the outer memory and what was not data memory, keeping the callee-saved
registers and the mapped memory but what the runtime may own; `B` then under the call's ghosts. -/
theorem frameCall {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own))
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hAd : A.dirty = [(0, 0, fsz)]) (hAb : A.born = [])
    (hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      ¬ Unm x.m0 (b + BitVec.ofNat 64 i))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {Stp : MachineState → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res [] A B p S limF clim [] = true) (hclim : ∀ q ∈ clim, q.1 = 0 ∧ q.2.2 ≤ fsz)
    (hB0 : B.rs[0]? = some (17, fsz + 8)) (hBd : B.dirty = [(0, 0, fsz)])
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a ↦ InLim (A.envAt k g st.data) clim a ∨ x.Out a ∨
        Unm x.m0 a) ∧ KeptRel (rtRel fun a ↦ x.σ0.own a ∨ Unm x.m0 a) st1.data.dmem st2.data.dmem ∧
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧
      Fresh2 x.m0 st2.data x.Out B (gC σ res [] (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k x.m0 fsz x.Out NoH B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2 (rtRel x.σ0.own) ∨ Stp st2)
        st1 := by
  obtain ⟨hσ, hres⟩ := call_fixed hok
  refine At2.callS hA hm hpc hspec hPc hi (Rc := fun a ↦ x.Out a ∨ Unm x.m0 a) hok fun st2 hq ↦ ?_
  obtain ⟨hso, hk, hsv, hfr, hal, hbd, hP⟩ := hB st2 hq
  have h17 : gC σ res [] (A.envAt k g st.data) st2.data 17 = g 17 := gC_low hσ hres (by decide)
  refine ⟨⟨hso.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hb j hj hrc ↦ ?_,
      hk.map_rt (f := fun R a ↦ (x.Out a ∨ Unm x.m0 a) ∧ (R a ∨ Unm x.m0 a))
        fun a h ↦ ⟨h.imp_left fun h ↦ .inr (.inl h), h⟩, hsv⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, hfr, hal, hbd, fun a h ↦ ?_, hP⟩
  · rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr h))
  · rcases hrc with h | h
    · exact hA.outer r b n hb (by rw [hAb]; exact List.not_mem_nil) j hj h
    · exact hmap r b n hb j hj h
  · rcases h with h | h
    · refine .inl (cov_frame hA0 hB0 hBd h17 (lim := A.dirty ++ limF ++ clim) (fun q hq ↦ ?_) h)
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · rw [hAd, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
        · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
      · exact hclim q hq
    · exact h.elim

end

/-! ## The runtime at a call -/

section
variable [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off' : Nat}
  {lines : Nat → BitVec 64 × Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A call into the runtime that gives it nothing keeps it**: as `RtNow.of_rtPost`, the bytes
`G` the call writes in no worker's scratch, the runtime given none of them (`NoGift`). -/
theorem RtNow.noGift {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m1 m2 : MachineData}
    {bs' : List (BitVec 64 × Nat)}
    (htls0 : ProverAsm.Runtime.TlsScratch σ0 T tbs off' lines m0.dmem)
    (htls : ProverAsm.Runtime.TlsScratch σ T tbs off' lines m1.dmem)
    (hown : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p) (hthr0 : SameThreads σ0 σ) (hk0 : KeptOff σ0.own m0.dmem m1.dmem)
    (hhole : ∀ q, InHole q → Unm m0 q → (m1.dmem.get? q).isNone) (hhk : HoleKept m1 m2)
    (hpost : RtPost rt S σ σ' G m1 m2) (hng : NoGift σ σ' m1)
    (hGc : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off') scratchCellBytes p → ¬ G p)
    (hcell : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off') scratchCellBytes p → ¬ scratch m1 S p)
    (hlive : σ'.live = bs' ++ σ0.live)
    (hborn : ∀ b ∈ bs', ∀ i < b.2,
      σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)) :
    ProverAsm.Witness.X64.Tramp.RtNow rt T tbs off' lines σ0 m0 bs' m2.dmem := by
  obtain ⟨hsv, hinv, hla, hso, -, hgot, hthr⟩ := hpost
  -- A byte that was mapped at the entry, neither the runtime's then nor now, does not come to it.
  have notOwn' : ∀ p, ¬ σ.own p → ¬ σ0.own p ∧ ¬ Unm m0 p → ¬ σ'.own p := fun p hn h0 ho ↦ by
    rcases hng p ho with h | h
    · exact hn h
    · exact (ProverAsm.Witness.X64.Tramp.own_or_unm hk0 h).elim h0.1 h0.2
  refine ⟨σ', ⟨hinv, hla, hgot⟩, fun i hi ↦ ⟨?_, fun hpos ↦ ?_, (htls i hi).2.2.1,
    fun p hp ↦ ⟨notOwn' p ((htls i hi).2.2.2.1 p hp).1 (ProverAsm.Witness.X64.Tramp.cell_off htls0 hi hp),
      ((htls i hi).2.2.2.1 p hp).2⟩,
    (congrFun hthr.1 i).trans (htls i hi).2.2.2.2.1,
    fun p hp ↦
      let hw := (htls i hi).2.2.2.2.2.1 p hp
      ⟨hsv.2 p (fun h ↦ h.elim hw.2.1 id) hw.1,
        notOwn' p hw.2.1 (ProverAsm.Witness.X64.Tramp.word_off htls0 hi hp), hw.2.2⟩,
    fun p hp b hb hin ↦ ?_⟩, hlive, fun p hp ↦ ?_, hborn,
    fun q hq hu ↦ hhk q hq (hhole q hq hu), hthr.1.trans hthr0.1, hthr.2.trans hthr0.2⟩
  · refine (htls i hi).1.of_inScratch (fun q hq hm ↦ ?_) hso fun j hj hm hR ↦ ?_
    · -- The cell is none of the runtime's memory; the line is a live block after the call.
      rcases hq with hq | hq
      · exact hsv.2 q (fun h ↦ h.elim ((htls i hi).2.2.2.1 q hq).1 id) hm
      · have hpos : 0 < (lines i).2 := by
          rcases Nat.eq_zero_or_pos (lines i).2 with h0 | h0
          · exfalso; unfold InRange lineBlock at hq; simp [h0] at hq
          · exact h0
        obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hq
        exact (hla.2.2 _ (by rw [hlive]; exact List.mem_append_right _ ((htls0 i hi).2.1 hpos))).1 j hj
    have hin : InRange (scratchCell (tbs i) off') scratchCellBytes
        (scratchCell (tbs i) off' + BitVec.ofNat 64 j) := by
      rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      simp only [scratchCellBytes] at hj ⊢
      omega
    rcases hR with h | h | h | h
    · exact ((htls i hi).2.2.2.1 _ hin).1 h
    · exact hcell i hi _ hin h
    · exact hGc i hi _ hin h
    · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · rw [hlive]
    exact List.mem_append_right _ ((htls0 i hi).2.1 hpos)
  · -- A live block is the entry's, or its bytes were the runtime's or unmapped at the entry.
    rw [hlive] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
      have h0 := hp.elim (ProverAsm.Witness.X64.Tramp.cell_off htls0 hi) (ProverAsm.Witness.X64.Tramp.word_off htls0 hi)
      exact (hborn b hb j hj).elim h0.1 h0.2
    · exact (htls0 i hi).2.2.2.2.2.2 p hp b hb hin
  · rcases hng p hp with h | h
    · exact hown p h
    · exact ProverAsm.Witness.X64.Tramp.own_or_unm hk0 h

end

section
variable [Host] {x : Ctx}

/-- RSP at a call from the frame's base. -/
theorem Ok.callRsp (hx : Ok x) : (x.fb - BitVec.ofNat 64 x.S').toNat = x.fb.toNat - x.S' := by
  have := hx.fb_toNat; have := hx.rsp_toNat; have := hx.big
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

/-- **The callee's stack is the outer stack**, at a call from RSP the frame's base. -/
theorem Ok.calleeOut (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fb) {a : BitVec 64}
    (h : scratch m1 x.S' a) : InRange x.lo (x.fb - x.lo).toNat a ∧ scratchRet x.m0 x.S a := by
  have hfb := hx.fb_toNat
  have hlo := hx.lo_toNat
  have := hx.big
  have := hx.rsp_toNat
  have e2 := hx.callRsp
  have e : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  unfold scratch at h
  rw [hr, inRange_iff (by omega), e2] at h
  refine ⟨by rw [e, inRange_iff (by omega)]; omega, hx.stackOf (by omega) (by omega)⟩

/-- A byte of the callee's stack or its return address is on the claim's stack. -/
theorem Ok.calleeRet' (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fb) {a : BitVec 64}
    (h : scratchRet m1 x.S' a) : scratchRet x.m0 x.S a := by
  have hfb := hx.fb_toNat
  have hlo := hx.lo_toNat
  have := hx.big
  have := hx.rsp_toNat
  have e2 := hx.callRsp
  unfold scratchRet at h
  rw [hr, inRange_iff (by omega), e2] at h
  exact hx.stackOf (by omega) (by omega)

/-- **The runtime's precondition at a call** from RSP the frame's base. -/
theorem Ok.rtPreF (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fb)
    (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem m1.dmem)
    {σ : RtState} (hrt : RtAt x.rt σ m1.dmem) (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) :
    RtPre x.rt x.S' σ m1 := by
  have hfb := hx.fb_toNat
  have := hx.big
  have := hx.rsp_toNat
  refine ⟨⟨by rw [hr]; omega, by rw [hr]; omega, fun i hi ↦ hx.stackKept hk (hx.calleeRet' hr (by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi))⟩,
    hrt.1, hrt.2.1, fun p hp ho ↦ ?_, hrt.2.2, fun l hl i hi h ↦ ?_⟩
  · have hs := hx.calleeRet' hr hp
    rcases hown p ho with h | h
    · exact (hx.stackOff hs).1 h
    · exact (hx.stackOff hs).2.1 h
  · exact (hx.offRt _ (.inr (hx.calleeRet' hr h))).2.1 l hl i hi
      (ProverAsm.Witness.X64.Tramp.inRange_one.mpr rfl)

end

/-! ## A cut reached by a run that writes the output -/

section
variable [Kraken.Labels]

theorem eval_pure {E1 E2 : Env} (hv : E1.vars = E2.vars) (hr : E1.regions = E2.regions) :
    ∀ {s : Sym}, pureS s = true → s.eval E1 = s.eval E2
  | .lit _, _ | .label _, _ => rfl
  | .var _, _ => by simp [Sym.eval, hv]
  | .ptr _ _, _ => by simp [Sym.eval, Env.base, hr]
  | .bin op w a b, h => by
    simp only [pureS, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_pure hv hr h.1, eval_pure hv hr h.2]
  | .un op w a, h => by
    simp only [pureS] at h
    simp only [Sym.eval, eval_pure hv hr h]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [pureS] at h

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A cut reached by a run that writes only outer bytes**: `B`, with `A`'s regions, dirty
ranges, labels and read-only regions, its words pure and `A`'s, at the run's end, given its
registers, aliases and bounds there. -/
theorem At2.stay {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born) (hd : B.dirty = A.dirty)
    (hlu : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2) (hv : B.vregs = [])
    (hw : ∀ w ∈ B.words, w ∈ A.words ∧ pureS w.v = true)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hk : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hR : ∀ a, R a → InLim (A.envAt k g st.data) A.dirty a ∨ x.Out a)
    (hwR : ∀ w ∈ B.words, ∀ i < w.n, ¬ R ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g st'.data))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g st'.data) =
      (B.envAt k g st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st'.data)).toNat < q.2)
    (hP : P' g st'.data) : At2 k x.m0 fsz x.Out NoH B P' g st' (rtRel x.σ0.own) := by
  have hreg : (B.envAt k g st'.data).regions = (A.envAt k g st.data).regions := by
    show B.regions g = A.regions g
    unfold Cut.regions; rw [hrs]
  refine At2.reach_drop hA hpc (X := []) (by rw [hrs, List.append_nil]) hro
    (fun r _ ↦ by rw [hborn]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk hso
    (fun a h ↦ ?_) ?_ hP
  · rcases h with h | h | h
    · refine .inl ?_
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      exact ⟨q, by rw [hd]; exact hq, b, sz, by rw [hreg]; exact hb, h1, h2⟩
    · exact h.elim
    · rcases hR a h with h | h
      · refine .inl ?_
        obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        exact ⟨q, by rw [hd]; exact hq, b, sz, by rw [hreg]; exact hb, h1, h2⟩
      · exact .inr (.inr h)
  · refine Cut2.match_of hregs (fun w hw' i hi ↦ ?_) (fun q hq ↦ ?_) hal
      (fun q hq ↦ by rw [hv] at hq; cases hq) hbd
    · obtain ⟨hwA, hpure⟩ := hw w hw'
      have hold := hA.m.known w hwA i hi
      have hbase : (B.envAt k g st'.data).base w.r = (A.envAt k g st.data).base w.r := by
        simp only [Env.base]; rw [hreg]
      show st'.data.dmem.get? ((B.envAt k g st'.data).base w.r + _) =
        some (Sym.byteOf (w.v.eval (B.envAt k g st'.data)) i)
      rw [hbase, eval_pure (E1 := B.envAt k g st'.data) (E2 := A.envAt k g st.data) rfl hreg hpure, hso _ (hwR w hw' i hi)]
      exact hold
    · have := hA.m.labels q.1 q.2 (hlu q hq)
      have hbase : (B.envAt k g st'.data).base q.2 = (A.envAt k g st.data).base q.2 := by
        simp only [Env.base]; rw [hreg]
      show (B.envAt k g st'.data).base q.2 = _
      rw [hbase]; exact this

/-- **`At2.stay` for a run that keeps the registers `kp`**: `B`'s registers are `A`'s, pure, kept. -/
theorem At2.stayR {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own)) (kp : Reg64 → Prop)
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born) (hd : B.dirty = A.dirty)
    (hlu : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2) (hv : B.vregs = [])
    (hw : ∀ w ∈ B.words, w ∈ A.words ∧ pureS w.v = true)
    (hBr : ∀ p ∈ B.regs, A.S.reg p.1 = some p.2 ∧ kp p.1 ∧ pureS p.2 = true)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hk : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hR : ∀ a, R a → InLim (A.envAt k g st.data) A.dirty a ∨ x.Out a)
    (hwR : ∀ w ∈ B.words, ∀ i < w.n, ¬ R ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hkr : ∀ r, kp r → st'.data.regs.get64 r = st.data.regs.get64 r)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g st'.data) =
      (B.envAt k g st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st'.data)).toNat < q.2)
    (hP : P' g st'.data) : At2 k x.m0 fsz x.Out NoH B P' g st' (rtRel x.σ0.own) := by
  have hreg : (B.envAt k g st'.data).regions = (A.envAt k g st.data).regions := by
    show B.regions g = A.regions g
    unfold Cut.regions; rw [hrs]
  refine At2.stay hA hrs hro hborn hd hlu hv hw hpc hk hso hR hwR (fun p hp ↦ ?_) hal hbd hP
  obtain ⟨h1, h2, h3⟩ := hBr p hp
  rw [hkr _ h2, hA.m.regs _ _ h1, eval_pure (E1 := A.envAt k g st.data) (E2 := B.envAt k g st'.data) rfl hreg.symm h3]

/-- **`At2.stay` for a run that keeps every register but RAX.** -/
theorem At2.stayK {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born) (hd : B.dirty = A.dirty)
    (hlu : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2) (hv : B.vregs = [])
    (hw : ∀ w ∈ B.words, w ∈ A.words ∧ pureS w.v = true)
    (hBr : ∀ p ∈ B.regs, A.S.reg p.1 = some p.2 ∧ p.1 ≠ .rax ∧ pureS p.2 = true)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hk : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hR : ∀ a, R a → InLim (A.envAt k g st.data) A.dirty a ∨ x.Out a)
    (hwR : ∀ w ∈ B.words, ∀ i < w.n, ¬ R ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hkr : ∀ r, r ≠ .rax → st'.data.regs.get64 r = st.data.regs.get64 r)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g st'.data) =
      (B.envAt k g st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st'.data)).toNat < q.2)
    (hP : P' g st'.data) : At2 k x.m0 fsz x.Out NoH B P' g st' (rtRel x.σ0.own) :=
  At2.stayR hA (· ≠ .rax) hrs hro hborn hd hlu hv hw hBr hpc hk hso hR hwR hkr hal hbd hP

end

/-! ## A copy into the output, part by part -/

/-- `LvCopy` from nothing copied. -/
theorem LvCopy.start {y : LeavesJob} {d0 d : DataMem} {lv : Levels} (h : LvAt y d0 lv d)
    (dst src : BitVec 64) : LvCopy y d0 lv dst src 0 d :=
  ⟨fun p hp _ ↦ h p hp, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- **One more part of a copy**: `k` bytes from `c` copied, memory written only there and in `W`,
which misses the output and the source. -/
theorem LvCopy.step {y : LeavesJob} {d0 d d' : DataMem} {lv : Levels} {dst src : BitVec 64} {c k n : Nat}
    (h : LvCopy y d0 lv dst src c d) (hcp : Copied d d' (dst + BitVec.ofNat 64 c) (src + BitVec.ofNat 64 c) k)
    {W : BitVec 64 → Prop} (hso : SameOutside d d' (fun p ↦ InRange (dst + BitVec.ofNat 64 c) k p ∨ W p))
    (hW : ∀ p, W p → ¬ y.Out p) (hWs : ∀ i < n, ¬ W (src + BitVec.ofNat 64 i))
    (hck : c + k ≤ n) (hdn : NoWrap dst n) (hsn : NoWrap src n) (hap : Apart dst n src n)
    (hdo : ∀ i < n, y.Out (dst + BitVec.ofNat 64 i)) :
    LvCopy y d0 lv dst src (c + k) d' := by
  unfold NoWrap at hdn hsn
  unfold Apart at hap
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hso' : SameOutside d d' W := fun p hp ↦ hso p fun hh ↦ hh.elim
      (fun h' ↦ by unfold InRange at h'; omega) hp
    refine ⟨fun p hp hin ↦ (hso' p (hW p · hp)).trans (h.1 p hp hin), fun i hi ↦ ?_⟩
    rw [hso' _ (hWs i (by omega)), hso' _ fun hw ↦ hW _ hw (hdo i (by omega))]
    exact h.2 i hi
  have hdc : (dst + BitVec.ofNat 64 c).toNat = dst.toNat + c := toNat_add_ofNat_of (by omega)
  have hsrc : ∀ i < n, d'.get? (src + BitVec.ofNat 64 i) = d.get? (src + BitVec.ofNat 64 i) := by
    intro i hi
    refine hso _ fun hh ↦ hh.elim (fun hin ↦ ?_) (hWs i hi)
    rw [inRange_iff (by omega), hdc, toNat_add_ofNat_of (by omega)] at hin
    omega
  refine ⟨fun p hp hin ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hso p fun hh ↦ hh.elim (fun h' ↦ hin ?_) (hW p · hp)]
    · exact h.1 p hp fun h' ↦ hin (by rw [inRange_iff (by omega)] at h' ⊢; omega)
    · rw [inRange_iff (by omega), hdc] at h'; rw [inRange_iff (by omega)]; omega
  · rw [hsrc i (by omega)]
    have hdi : (dst + BitVec.ofNat 64 i).toNat = dst.toNat + i := toNat_add_ofNat_of (by omega)
    by_cases hic : i < c
    · rw [hso _ fun hh ↦ hh.elim (fun hin ↦ ?_) (fun hw ↦ hW _ hw (hdo i (by omega)))]
      · exact h.2 i hic
      · rw [inRange_iff (by omega), hdc, hdi] at hin; omega
    · have e : ∀ Z : BitVec 64, Z + BitVec.ofNat 64 i = Z + BitVec.ofNat 64 c + BitVec.ofNat 64 (i - c) :=
        fun Z ↦ by rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add, Nat.add_sub_cancel' (by omega)]
      rw [e dst, hcp (i - c) (by omega), ← e src]

end

end ProverX64V3Clmul.Pool.Leaves
