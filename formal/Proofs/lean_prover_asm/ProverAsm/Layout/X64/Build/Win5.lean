module

public import ProverAsm.Layout.X64.Build.Link4

/-!
# The memory's four windows at D4's start

S4's last table ends (`cRf 5` or `cFl 5`, to D4's start `c5`) by checking that the first four windows (the memory's
columns: the cells' three limbs and their `g_powers` entry) each have the memory's length (`jne .LBB325_1073`, a
stop otherwise) and storing their addresses at `960(%rsp)` to `984(%rsp)`, ghosts 227 to 230 at `c5`. `Win5` states
both of the model: window `c < 4`'s length is the memory's, and, the memory not empty, ghost `227 + c` its address (an
empty window's address word is any, `WinsAt`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Win)
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **The memory's four windows at `c5`**: window `c < 4` of the model has the memory's length and, the memory not
empty, its address at ghost `227 + c`. -/
def Win5 (a : BuildArgs) (M : Model4) (g : Nat → BitVec 64) : Prop :=
  ∀ c < 4, (M.wins.getD c Win.empty).len = a.run.mem.len ∧ (a.run.mem.len ≠ 0 →
    g (227 + c) = M.ba.at (M.wins.getD c Win.empty).buf + BitVec.ofNat 64 (8 * (M.wins.getD c Win.empty).off))


/-! ## From the edge's check -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

omit [Host] in
/-- A word of `UsizeAt` read by a load from its region's base. -/
theorem load_usizeAt {env : Env} {r o n : Nat} (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) n) :
    env.load r o 8 = BitVec.ofNat 64 n :=
  (NativeRustcProverX64.Transcript.load_word (w := n.toUInt64) h.2).trans
    (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt h.1]))

/-- **The memory's length** (ghost 24), the start's `exec.mem.len`. -/
theorem start_memLen (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    g 24 = BitVec.ofNat 64 a.run.mem.len ∧ a.run.mem.len < 2 ^ 64 := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 1 = proveBuildLoc.exec m0 := by
    show ((c0.regions (startG it m0))[1]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have hu : UsizeAt m0.dmem (off (proveBuildLoc.exec m0) 24) a.mem.len := h.args.1.1.2.1
  refine ⟨?_, hu.1⟩
  rw [hσ 24 (by omega) (by omega), show sv σ0 24 = .load 1 24 8 from rfl]
  exact load_usizeAt (by rw [hb]; exact hu)

/-- **`Win5` from the edge to `c5`** (`win5Ok`): at the walk's start the windows (`WinsAt`, ghost 173 their block, region
`rWin`) and the memory's length (ghost 24); the leaf's conditions give each length the memory's, its ghosts the
windows' addresses. -/
theorem win5_of_leaf {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {lf : Leaf} {M : Model4}
    (hAr : A.rs[rWin]? = some (173, 16 * nCols)) (hw : win5Ok lf = true)
    (hc : CondsOk (A.envAt k g d) lf.conds) (hWa : WinsAt d.dmem (g 173) M.ba M.wins)
    (h24 : g 24 = BitVec.ofNat 64 a.run.mem.len) (hlen : a.run.mem.len < 2 ^ 64) :
    Win5 a M (gOf (σ5 lf.S) (A.envAt k g d)) := by
  simp only [win5Ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw
  obtain ⟨hσ, hcs⟩ := hw
  have hbase : (A.envAt k g d).base rWin = g 173 := by
    show ((A.regions g)[rWin]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hAr]
    rfl
  have hmem : (A.envAt k g d).mem0 = d.dmem := rfl
  obtain ⟨hsz, hwa⟩ := hWa
  intro c hc4
  have hcs' : c < M.wins.size := by rw [hsz]; exact Nat.lt_of_lt_of_le hc4 (by decide)
  have hget : M.wins.getD c Win.empty = M.wins[c] := by simp [Array.getD, hcs']
  obtain ⟨hl, ha⟩ := hwa c hcs'
  have offE : ∀ o, off (g 173) o = (A.envAt k g d).base rWin + BitVec.ofNat 64 o := fun o => by rw [hbase]
  -- the length
  have hcond := mem_of_allOf hc (List.elem_iff.mp (by simpa using hcs c hc4))
  simp only [lenCond5, SBool.eval, CmpOp.apply, Bool.not_eq_false'] at hcond
  rw [Sym.eval, Sym.eval, load_usizeAt (by rw [hmem, ← offE]; exact hl)] at hcond
  simp only [low_W64, beq_iff_eq] at hcond
  have hlen' : M.wins[c].len = a.run.mem.len := by
    have := congrArg BitVec.toNat (hcond.trans ((show (A.envAt k g d).vars 24 = g 24 from rfl).trans h24))
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl.1, Nat.mod_eq_of_lt hlen] at this
  refine ⟨by rw [hget, hlen'], fun hne => ?_⟩
  -- the address
  have hsv : sv (σ5 lf.S) (227 + c) = .load rWin (16 * c) 8 := by
    rw [hσ]
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hu := ha (by rw [hlen']; exact hne)
  show (sv (σ5 lf.S) (227 + c)).eval (A.envAt k g d) = _
  rw [hsv, Sym.eval, load_usizeAt (by rw [hmem, ← offE]; exact hu), hget]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- **`Win5` at an edge to `c5`** from a cut with S3's regions and S4's buffers (`P4B`), its leaf's check
`win5Ok`. -/
theorem win5_at (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAr : A.rs = rs3)
    {R : RtState → MachineData → Prop} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4}
    {b : ProverAsm.Model.Witness.Columns.Bufs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A (P4B R X σs T sc pool wp k tb m0 M b) g st) {lf : Leaf} (hw : win5Ok lf = true)
    (hc : CondsOk (A.envAt k g st.data) lf.conds) : Win5 a M (gOf (σ5 lf.S) (A.envAt k g st.data)) := by
  obtain ⟨⟨⟨hB, σ, ⟨-, -, -, hBf⟩, -⟩, -⟩, -⟩ := hA.p.1
  obtain ⟨h24, hlen⟩ := start_memLen h hB
  exact win5_of_leaf (by rw [hAr]; rfl) hw hc hBf.2.2.2.1 h24 hlen

end

end

end ProverAsm.Layout.X64.Build
