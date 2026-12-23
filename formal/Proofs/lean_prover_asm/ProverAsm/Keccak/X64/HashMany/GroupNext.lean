module

public import ProverAsm.Keccak.X64.HashMany.TlOut
public import Elf.X64.Sym.Cfg.At2Reach

/-!
# After the last block: the next group or the remainder

The block after the last block's loop (`outC_next`) advances the group's registers and frame words
to the next group's and jumps back to the group's head (`groupC`) while bytes of `out` are left
(R14), else falls through to the remainder (`remC`). Both cuts have `tlC`'s first ten regions; the
group's bytes of `out` become heap part and the return address's slot outer memory
(`At2.reach_drop`).

- `σn`: the next group's ghosts over `tlC`'s: its index, the input pointers advanced by four
  inputs (RBX), the bytes left less 128, its digests' place 128 further;
- `keptW`: a word the frame keeps through the loop and the block (outside `postLim`), over ghosts
  other than the group's; `nextW`: the words the block writes;
- `groupAt_next`: the ghosts `σn` gives are group `G + 1`'s;
- `tl_next`: from `tlC` to `groupC` (`GroupP`, group `G + 1`) or `remC` (`RemP`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The next group's ghosts over `tlC`'s: its index (RDI), the input pointers advanced by four
inputs (RBX, R11 and the frame's), the bytes left less 128 (R14), its digests' place (RAX). -/
def σn : List (Nat × Sym) :=
  [(30, .bin .add .W64 (.var 30) (.lit 1)),
    (31, .bin .add .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.var 31)),
    (32, .bin .add .W64 (.lit 18446744073709551488) (.var 32)),
    (33, .bin .add .W64 (.lit 128) (.var 33))] ++
  [34, 35, 36, 37, 38, 39, 41].map fun j =>
    (j, .bin .add .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.var j))

/-- A value of ghosts other than the group's (30 to 41), the first ten regions' bases and labels. -/
def stableS : Sym → Bool
  | .lit _ | .label _ => true
  | .var i => decide (i < 30 ∨ 41 < i)
  | .ptr r _ => decide (r < 10)
  | .bin _ _ a b => stableS a && stableS b
  | .un _ _ a => stableS a
  | _ => false

/-- A word the frame keeps through the loop and the block after it: one of `tlC`'s, of ghosts other
than the group's, in one of the first ten regions, outside `postLim`. -/
def keptW (w : Write) : Bool :=
  stableS w.v && decide (w ∈ tlC.words) && decide (w.r < 10) &&
    decide (w.off + w.n ≤ sizeAt tlC.toCut w.r) &&
    (w.r != 9 || postLim.all fun q =>
      q.1 != 0 || decide (w.off + w.n ≤ q.2.1) || decide (q.2.2 ≤ w.off))

/-- The frame's words the block after the loop writes, offset and ghost: the next group's digests'
place and input pointers. -/
def nextW : List (Nat × Nat) :=
  [(424, 33), (672, 34), (680, 35), (688, 36), (696, 37), (736, 38), (744, 39), (752, 41)]

end

theorem group_words : groupC.words.all (fun w =>
    keptW w || nextW.any fun p => w == ⟨9, p.1, 8, .var p.2⟩) = true := by decide +kernel

theorem rem_words : remC.words.all keptW = true := by decide +kernel

theorem next_tl : ∀ p ∈ nextW.tail, (⟨9, p.1, 8, .var p.2⟩ : Write) ∈ tlC.words := by decide +kernel

theorem next_loop : ∀ p ∈ nextW, ∀ q ∈ loopLim, p.1 + 8 ≤ q.2.1 ∨ q.2.2 ≤ p.1 := by decide

theorem next_lt : ∀ p ∈ nextW, p.1 + 8 ≤ 3136 := by decide

theorem tl_rs : tlC.rs = groupC.rs ++ [(64, 8), (33, 128)] := by decide +kernel

theorem rem_rs : remC.rs = groupC.rs := rfl

theorem groupC_len : groupC.rs.length = 10 := by decide +kernel

theorem rs_ghosts : ∀ p ∈ groupC.rs, p.1 < 30 ∨ p.1 = 40 := by decide +kernel

theorem labels_ok : frameC.labels.all (fun p => frameC.labels.lookup p.1 == some p.2 &&
    decide (p.2 < 10)) = true := by decide +kernel

theorem bounds_ok : frameC.bounds.all (fun q => stableS q.1) = true := by decide +kernel

theorem code_167 : ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code[167]? =
    some (.label ".LLanesHashManyFromStateUninit_4") := by decide +kernel

theorem post_1840 : postOff + postBlk.length = 1840 := by decide +kernel

public section

theorem sv_σn {j : Nat} (h : j < 30 ∨ 41 < j ∨ j = 40) : sv σn j = .var j :=
  lookup_none' fun p hp => by
    simp only [σn, List.cons_append, List.map_cons, List.map_nil, List.mem_cons, List.nil_append,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; omega)

section
variable [Kraken.Labels]

theorem eval_stable {E1 E2 : Env} (hv : ∀ i, (i < 30 ∨ 41 < i) → E1.vars i = E2.vars i)
    (hb : ∀ r < 10, E1.base r = E2.base r) : ∀ {s : Sym}, stableS s = true → s.eval E1 = s.eval E2
  | .lit _, _ | .label _, _ => rfl
  | .var i, h => by
    simp only [stableS, decide_eq_true_eq] at h
    exact hv i h
  | .ptr r _, h => by
    simp only [stableS, decide_eq_true_eq] at h
    simp only [Sym.eval, hb r h]
  | .bin op w a b, h => by
    simp only [stableS, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_stable hv hb h.1, eval_stable hv hb h.2]
  | .un op w a, h => by
    simp only [stableS] at h
    simp only [Sym.eval, eval_stable hv hb h]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [stableS] at h

omit [Kraken.Labels] in
theorem envOf_regs (E : Env) (d : MachineData) (r : Reg64) : (envOf E d).regs r = d.regs.get64 r :=
  rfl

omit [Kraken.Labels] in
/-- A cut with the first of `A`'s regions has their bases where the ghosts agree. -/
theorem regions_prefix {A B : Cut} {X : List (Nat × Nat)} (hrs : A.rs = B.rs ++ X)
    {g g' : Nat → BitVec 64} (hg : ∀ p ∈ B.rs, g' p.1 = g p.1) {r : Nat} (hr : r < B.rs.length) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get, hrs, List.getElem?_append_left hr]
  cases h : B.rs[r]? with
  | none => rfl
  | some p => simp [hg p (List.mem_of_getElem? h)]

omit [Kraken.Labels] in
/-- **The next group's ghosts**: group `G + 1`'s, while bytes of `out` are left. -/
theorem groupAt_next {m0 : MachineData} {g g' : Nat → BitVec 64} {G : Nat} (h : GroupAt m0 g G)
    (h3 : g 3 = reg m0 .rdx) (hG : G + 1 < outLenN m0 / 128)
    (h30 : g' 30 = g 30 + BitVec.ofNat 64 1)
    (h4 : ∀ j ∈ [31, 34, 35, 36, 37, 38, 39, 41], g' j = g 3 * BitVec.ofNat 64 4 + g j)
    (h32 : g' 32 = BitVec.ofNat 64 18446744073709551488 + g 32)
    (h33 : g' 33 = BitVec.ofNat 64 128 + g 33) : GroupAt m0 g' (G + 1) := by
  obtain ⟨e30, e33, e34, e35, e36, e37, e38, e39, e41, e31, e32⟩ := h
  have hL : g 3 * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * lenN m0) := by
    rw [h3]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm]
    rfl
  have hp : reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * (G + 1)) =
      reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G) + BitVec.ofNat 64 (4 * lenN m0) := by
    rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  have key : ∀ x : BitVec 64, BitVec.ofNat 64 (4 * lenN m0) +
      (reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G) + x) =
      reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * (G + 1)) + x := fun x => by
    rw [hp, ← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (4 * lenN m0))]
  have h4' : ∀ j ∈ [31, 34, 35, 36, 37, 38, 39, 41], g' j = BitVec.ofNat 64 (4 * lenN m0) + g j :=
    fun j hj => by rw [h4 j hj, hL]
  refine ⟨by rw [h30, e30, BitVec.ofNat_add], by rw [h33, e33, Nat.mul_succ, BitVec.ofNat_add,
    BitVec.add_comm (BitVec.ofNat 64 128), BitVec.add_assoc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h4' 34 (by simp), e34, hp, BitVec.add_comm]
  · rw [h4' 35 (by simp), e35, key]
  · rw [h4' 36 (by simp), e36, key]
  · rw [h4' 37 (by simp), e37, key]
  · rw [h4' 38 (by simp), e38, key]
  · rw [h4' 39 (by simp), e39, key]
  · rw [h4' 41 (by simp), e41, key]
  · rw [h4' 31 (by simp), e31, key]
  · rw [h32, e32, show 128 * (outLenN m0 / 128 - G) = 128 * (outLenN m0 / 128 - (G + 1)) + 128 by
      omega, BitVec.ofNat_add, BitVec.add_comm _ (BitVec.ofNat 64 128), ← BitVec.add_assoc,
      show BitVec.ofNat 64 18446744073709551488 + BitVec.ofNat 64 128 = 0#64 by decide,
      BitVec.zero_add]

end

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A word the frame keeps** through the loop and the block after it, over an environment
with `tlC`'s ghosts but the group's and `tlC`'s first ten regions' bases. -/
theorem kept_word (hA : At2 k m0 48 (Out S m0) (outH m0) tlC (TlP m0) g st)
    (hso : SameOutside st.data.dmem st'.data.dmem
      (InLim (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) postLim))
    {E' : Env} (hv : ∀ i, (i < 30 ∨ 41 < i) → E'.vars i = g i)
    (hb : ∀ r < 10, E'.base r = (tlC.envAt k g st.data).base r) {w : Write} (hw : keptW w = true)
    {i : Nat} (hi : i < w.n) :
    st'.data.dmem.get? (E'.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval E') i) := by
  simp only [keptW, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨hst, hmem⟩, hr10⟩, hsz⟩, hr9⟩ := hw
  obtain ⟨b2, n2, hb2, hn2⟩ := regions_of_sizeAt (g := g) hsz (by omega)
  have hwf := hA.wf
  have hnw2 := hwf.noWrap _ _ _ hb2
  have hto : (b2 + BitVec.ofNat 64 (w.off + i)).toNat = b2.toNat + (w.off + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [eval_stable (E2 := tlC.envAt k g st.data) hv hb hst, hb w.r hr10,
    Env.base_eq (env := tlC.envAt k g st.data) hb2]
  rw [hso _ fun hin => ?_]
  · rw [← Env.base_eq (env := tlC.envAt k g st.data) hb2]
    exact hA.m.known w hmem i hi
  · have h9 : (tlC.envAt k g st.data).regions[9]? = some (g 40, 3136) := rfl
    have h11 : (tlC.envAt k g st.data).regions[11]? = some (g 33, 128) := rfl
    rcases post_cases hin with ⟨q, hq, hq0, hq3, h1, h2⟩ | ⟨h1, h2⟩
    · rw [hto] at h1 h2
      by_cases h9w : w.r = 9
      · have := (hr9.resolve_left fun h => h h9w) q hq
        rw [h9w, show (tlC.regions g)[9]? = some (g 40, 3136) from rfl] at hb2
        cases hb2
        omega
      · have hd := hwf.disjointOf 9 w.r (g 40) b2 3136 n2
          (show 9 ∉ tlC.ro by decide) (Ne.symm h9w) h9 hb2
        omega
    · rw [hto] at h1 h2
      have hd := hwf.disjointOf 11 w.r (g 33) b2 128 n2
        (show 11 ∉ tlC.ro by decide) (by omega) h11 hb2
      omega

/-- **A word the block after the loop writes** (`nextW`): the next group's ghost. -/
theorem next_word (hA : At2 k m0 48 (Out S m0) (outH m0) tlC (TlP m0) g st) {d : MachineData}
    (hkr : ∀ r ∈ keepRegs, d.regs.get64 r = st.data.regs.get64 r)
    (hsoD : SameOutside st.data.dmem d.dmem
      (InLim (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) loopLim))
    (hw : (envOf (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) d).WFRo)
    (hm : Match (envOf (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) d) outC st'.data)
    {p : Nat × Nat} (hp : p ∈ nextW) {i : Nat} (hi : i < 8) :
    st'.data.dmem.get? (g 40 + BitVec.ofNat 64 (p.1 + i)) =
      some (byteOf (gOf σn (tlC.envAt k g st.data) p.2) i) := by
  have hE0 : (envOf (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) d).regions[0]? =
      some (g 40, 3136) := rfl
  have hnw := hA.wf.noWrap 9 _ _ (show (tlC.envAt k g st.data).regions[9]? = some (g 40, 3136)
    from rfl)
  have hld : ∀ q ∈ nextW.tail,
      (envOf (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) d).load 0 q.1 8 = g q.2 := by
    intro q hq
    have hT := load_known hA.m (next_tl q hq)
    rw [show (Sym.var q.2).eval (tlC.envAt k g st.data) = g q.2 from rfl] at hT
    rw [← hT]
    show BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map fun j =>
        (d.dmem.get? (g 40 + BitVec.ofNat 64 (q.1 + j))).getD 0)) =
      BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map fun j =>
        (st.data.dmem.get? (g 40 + BitVec.ofNat 64 (q.1 + j))).getD 0))
    have hq8 := next_lt q (List.mem_of_mem_tail hq)
    rw [List.map_congr_left fun j hj => by
      rw [hsoD _ fun hin => by
        obtain ⟨q', hq', -, h1, h2⟩ := loop_cases hin
        have := next_loop q (List.mem_of_mem_tail hq) q' hq'
        have hj8 := List.mem_range.mp hj
        rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
        omega]]
  have hrbx :
      d.regs.get64 .rbx = (Sym.bin .mul .W64 (.var 3) (.lit 4)).eval (tlC.envAt k g st.data) :=
    (hkr .rbx (by simp [keepRegs])).trans (hA.m.regs .rbx _ rfl)
  obtain ⟨-, -, -, h424, hoth, -⟩ := outC_next
  have hv : (loadSym outC.mem 0 p.1 8).eval
      (envOf (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) d) =
      gOf σn (tlC.envAt k g st.data) p.2 := by
    have hp' := hp
    simp only [nextW, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ((424, 33) : Nat × Nat).1 = outPtrOff from rfl, h424]
      exact (hkr .rax (by simp [keepRegs])).trans (hA.m.regs .rax _ rfl)
    all_goals
      rw [hoth _ (by simp)]
      show BinOp.apply .add .W64 (d.regs.get64 .rbx) (Env.load _ 0 _ 8) = _
      rw [hrbx, hld _ (by simp [nextW])]
      rfl
  have hl := (hm.loadSym_ro hw hE0 (o := p.1) (n := 8) (next_lt p hp) (by omega)).1
  rw [hv] at hl
  have := bytesAt_of_loadInt hl i (by simpa using hi)
  rwa [Hasher.add_ofNat_add, List.getElem_map, List.getElem_range] at this

/-- **What the loop and the block after it write**, and `tlC`'s dirty ranges, at a cut with the
frame: the cut's dirty ranges, `out` (the group's 128 bytes) or outer memory (the return
address's slot below the frame). -/
theorem cov_next (hpre : HashManyPre S m0) (hA : At2 k m0 48 (Out S m0) (outH m0) tlC (TlP m0) g st)
    {C : Cut2} {g' : Nat → BitVec 64}
    (hreg : ∀ r < 10, (C.regions g')[r]? = (tlC.regions g)[r]?)
    (hd0 : (0, 0, 48) ∈ C.dirty) (hd9 : (9, 0, 3136) ∈ C.dirty) {G : Nat}
    (hGA : GroupAt m0 g G) (hG : G < outLenN m0 / 128) (a : BitVec 64)
    (h : InLim (tlC.envAt k g st.data) tlC.dirty a ∨ outH m0 g a ∨
      InLim (renEnv (tlC.envAt k g st.data) πT (startA 0).roRegions) postLim a) :
    InLim (C.envAt k g' st'.data) C.dirty a ∨ outH m0 g' a ∨ Out S m0 a := by
  obtain ⟨-, h40, h64, -⟩ := hA.p
  obtain ⟨hnR, -, hb1, -⟩ := stack_nums hpre
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h
  · simp only [tlC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨(0, 0, 48), hd0, b, sz, (hreg 0 (by decide)).trans hb, h1, h2⟩
    · exact .inl ⟨(9, 0, 3136), hd9, b, sz, (hreg 9 (by decide)).trans hb, h1, h2⟩
    · rw [show (tlC.envAt k g st.data).regions[(10, 0, 8).1]? = some (g 64, 8) from rfl] at hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      dsimp only at h1 h2
      rw [h64, e8] at h1 h2
      exact .inr (.inr ((out_iff hnR).mpr ⟨by omega, by omega⟩))
  · exact .inr (.inl h)
  · rcases post_cases h with ⟨q, -, -, hsz, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨(9, 0, 3136), hd9, g 40, 3136, (hreg 9 (by decide)).trans rfl,
        by dsimp only; omega, by dsimp only; omega⟩
    · refine .inr (.inl ?_)
      obtain ⟨-, -, -, -, -, -, -, -, ⟨-, honw, -⟩, -⟩ := hpre
      unfold NoWrap at honw
      unfold outLenN at hG
      rw [hGA.2.1, toNat_add_ofNat _ _ (by omega)] at h1 h2
      show (a - reg m0 .r8).toNat < outLenN m0
      rw [toNat_sub_of_le _ _ (by omega)]
      unfold outLenN
      omega

/-- **After the last block**: from `tlC`, the loop and the block after it, then the next group's
head (`groupC`, group `G + 1`) while bytes of `out` are left, else the remainder's (`remC`). -/
theorem tl_next {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) tlC (TlP m0) g st) (hnn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) groupC (GroupP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30 + 1#64) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) remC (RemP m0) g' st' ∧ NoNew m0 st'.data) st := by
  obtain ⟨hdf0, h40, -, hst, -⟩ := hA.p
  obtain ⟨G, hG, hGA, hev⟩ := tl_out hR hp hpre hA
  refine hev.monoR fun st' h => ?_
  obtain ⟨d, hw, hm, hpc, hout, hk, hso, hdf, hkr, hsoD⟩ := h
  -- The loop and the block after it write in the frame and the group's bytes of `out`.
  have hnn' : NoNew m0 st'.data := hnn.of_regions hA.wf rfl hso fun a h => by
    rcases post_cases h with ⟨q, -, -, hsz, h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨9, g 40, 3136, rfl, by omega, by omega⟩
    · exact ⟨11, g 33, 128, rfl, h1, h2⟩
  obtain ⟨hrsp, hr11, hkeep, -, -, hexit⟩ := outC_next
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hn := (reg m0 .r9).isLt
  -- R14: the bytes of `out` left after this group.
  have hr14 : d.regs.get64 .r14 = BitVec.ofNat 64 (128 * (outLenN m0 / 128 - (G + 1))) := by
    rw [hkr .r14 (by simp [keepRegs]), hA.m.regs .r14 _ rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488) (g 32) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hGA.2.2.2.2.2.2.2.2.2.2, show 128 * (outLenN m0 / 128 - G) =
      128 * (outLenN m0 / 128 - (G + 1)) + 128 by omega, BitVec.ofNat_add,
      BitVec.add_comm _ (BitVec.ofNat 64 128), ← BitVec.add_assoc,
      show BitVec.ofNat 64 18446744073709551488 + BitVec.ofNat 64 128 = 0#64 by decide,
      BitVec.zero_add]
  have hz : (BitVec.ofNat 64 (128 * (outLenN m0 / 128 - (G + 1))) == BitVec.ofNat 64 0) =
      decide (outLenN m0 / 128 ≤ G + 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold outLenN; omega)] at this
      omega
    · intro h
      rw [show outLenN m0 / 128 - (G + 1) = 0 by omega]
  rw [hexit] at hpc
  change st'.pc = if (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (d.regs.get64 .r14)
    (d.regs.get64 .r14)) (BitVec.ofNat 64 0))) = true then _ else _ at hpc
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hr14, hz] at hpc
  -- The frame's ghosts and regions, kept.
  let T := tlC.envAt k g st.data
  have hv : ∀ j, (j < 30 ∨ 41 < j ∨ j = 40) → gOf σn T j = g j := fun j hj => by
    rw [gOf, sv_σn hj]; rfl
  have hg : ∀ p ∈ groupC.rs, gOf σn T p.1 = g p.1 := fun p hp =>
    hv p.1 (by rcases rs_ghosts p hp with h | h <;> omega)
  have hborn : ∀ r < groupC.rs.length, (r ∈ groupC.born ↔ r ∈ tlC.born) := fun r hr => by
    rw [groupC_len] at hr
    show r ∈ ([] : List Nat) ↔ r ∈ [10]
    simp only [List.not_mem_nil, List.mem_singleton, false_iff]
    omega
  have hreg : ∀ r < 10, (groupC.regions (gOf σn T))[r]? = (tlC.regions g)[r]? := fun r hr =>
    regions_prefix tl_rs hg (by rw [groupC_len]; exact hr)
  have hregR : ∀ r < 10, (remC.regions g)[r]? = (tlC.regions g)[r]? := fun r hr =>
    regions_prefix (B := remC.toCut) tl_rs (fun _ _ => rfl) (by rw [rem_rs, groupC_len]; exact hr)
  by_cases hlast : outLenN m0 / 128 ≤ G + 1
  · -- The remainder.
    rw [decide_eq_true hlast] at hpc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    have hpc' : st'.pc = Host.addrOf (k + remC.i) := by rw [hpc, Nat.add_assoc, post_1840]; rfl
    have hbase : ∀ r < 10,
        (remC.env g st'.data (Host.addrOf (k + remC.ret)).toBitVec).base r = T.base r :=
        fun r hr => by
      show ((remC.regions g)[r]?.map (·.1)).getD 0 = ((tlC.regions g)[r]?.map (·.1)).getD 0
      rw [hregR r hr]
    refine .inr ⟨g, At2.reach_drop hA hpc' (by rw [rem_rs]; exact tl_rs) rfl hborn
      (fun _ _ => rfl) (fun _ _ => rfl) hk hso
      (cov_next hpre hA hregR (by simp [remC]) (by simp [remC]) hGA hG) ?_
      ⟨hdf.trans hdf0, h40, by rwa [show outLenN m0 / 128 = G + 1 by omega]⟩, hnn'⟩
    refine Cut2.match_of ?_ ?_ ?_ (fun p hp => by simp [remC] at hp)
      (fun p hp => by simp [remC] at hp) ?_
    · intro p hp
      simp only [remC, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp only
      · rw [hm.regs _ _ hrsp]
        simp only [Sym.eval]
        rw [hbase 9 (by decide)]
        rfl
      · rw [hm.regs _ _ (hkeep .rbp (by simp))]
        simp only [Sym.eval]
        rw [envOf_regs]
        rw [hkr .rbp (by simp [keepRegs]), hA.m.regs .rbp _ rfl, hbase 0 (by decide)]
        rfl
      all_goals
        rw [hm.regs _ _ (hkeep _ (by simp))]
        simp only [Sym.eval]
        rw [envOf_regs]
        rw [hkr _ (by simp [keepRegs]), hA.m.regs _ _ rfl]
        rfl
    · intro w hw i hi
      exact kept_word hA hso (fun _ _ => rfl) hbase (List.all_eq_true.mp rem_words w hw) hi
    · intro p hp
      have := List.all_eq_true.mp labels_ok p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rw [hbase p.2 this.2]
      exact hA.m.labels p.1 p.2 this.1
    · intro q hq
      rw [eval_stable (E1 := remC.env g st'.data (Host.addrOf (k + remC.ret)).toBitVec) (E2 := T)
        (fun _ _ => rfl) hbase (List.all_eq_true.mp bounds_ok q hq)]
      exact hA.m.bounds q.1 q.2 hq
  · -- The next group.
    have hlt : G + 1 < outLenN m0 / 128 := by omega
    rw [decide_eq_false hlast] at hpc
    simp only [Bool.not_false, ↓reduceIte] at hpc
    have hpc' : st'.pc = Host.addrOf (k + groupC.i) := hpc.trans (Placed.label hp code_167)
    have hbase : ∀ r < 10, (groupC.env (gOf σn T) st'.data
        (Host.addrOf (k + groupC.ret)).toBitVec).base r = T.base r := fun r hr => by
      show ((groupC.regions (gOf σn T))[r]?.map (·.1)).getD 0 =
        ((tlC.regions g)[r]?.map (·.1)).getD 0
      rw [hreg r hr]
    refine .inl ⟨gOf σn T, At2.reach_drop hA hpc' tl_rs rfl hborn hg
      (fun j hj => hv j (by omega)) hk hso
      (cov_next hpre hA hreg (by simp [groupC]) (by simp [groupC]) hGA hG) ?_ ?_, hnn', ?_⟩
    · refine Cut2.match_of ?_ ?_ ?_ (fun p hp => by simp [groupC] at hp)
        (fun p hp => by simp [groupC] at hp) ?_
      · intro p hp
        simp only [groupC, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
        · rw [hm.regs _ _ hrsp]
          simp only [Sym.eval]
          rw [hbase 9 (by decide)]
          rfl
        · rw [hm.regs _ _ (hkeep .rbp (by simp))]
          simp only [Sym.eval]
          rw [envOf_regs]
          rw [hkr .rbp (by simp [keepRegs]), hA.m.regs .rbp _ rfl, hbase 0 (by decide)]
          rfl
        all_goals
          first
          | rw [hm.regs _ _ hr11]
            show BinOp.apply .add .W64 (d.regs.get64 .rbx) (d.regs.get64 .r11) = _
            rw [hkr .rbx (by simp [keepRegs]), hkr .r11 (by simp [keepRegs]), hA.m.regs .rbx _ rfl,
              hA.m.regs .r11 _ rfl]
            rfl
          | rw [hm.regs _ _ (hkeep _ (by simp))]
            simp only [Sym.eval]
            rw [envOf_regs]
            rw [hkr _ (by simp [keepRegs]), hA.m.regs _ _ rfl]
            rfl
      · intro w hwm i hi
        have := List.all_eq_true.mp group_words w hwm
        simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
        rcases this with hkw | ⟨p, hp, rfl⟩
        · exact kept_word hA hso (fun j hj => hv j (by omega)) hbase hkw hi
        · rw [hbase 9 (by decide)]
          exact next_word hA hkr hsoD hw hm hp hi
      · intro p hp
        have := List.all_eq_true.mp labels_ok p hp
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rw [hbase p.2 this.2]
        exact hA.m.labels p.1 p.2 this.1
      · intro q hq
        rw [eval_stable
          (E1 := groupC.env (gOf σn T) st'.data (Host.addrOf (k + groupC.ret)).toBitVec) (E2 := T)
          (fun j hj => hv j (by omega)) hbase (List.all_eq_true.mp bounds_ok q hq)]
        exact hA.m.bounds q.1 q.2 hq
    · refine ⟨hdf.trans hdf0, (hv 40 (by omega)).trans h40,
        fun i hi => (hv (100 + i) (by omega)).trans (hst i hi), G + 1, hlt,
        groupAt_next hGA h3 hlt ?_ ?_ ?_ ?_, hout⟩
      · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      · intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 4)) (g _) = _
          simp only [BinOp.apply, low_W64, ext_W64]
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488) (g 32) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (g 33) = _
        simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]

end

end

end ProverAsm.Keccak.X64.HashMany
