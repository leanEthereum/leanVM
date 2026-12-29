module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Virt
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Rules
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec4

/-!
# `drop_glue::<Vec<Form>>` frees its forms and its buffer

`vecFormsTo`: the contract, from the placement of the code and `free`. The entry reads the `Vec`'s header and goes to
the loop, or past it for no form; `loop_at` is the loop, by `loop_call`; the end frees the buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (formBlocks Node word_of_bytes)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_append inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.KeccakGkr (scratch_iff scratchRet_iff inRange_num toNat_sub_of_le)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormVec4

@[expose] public section

/-- The function. -/
def vecFormsLabel : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt\
  1a_8verifier6layout4FormEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- The entry. -/
def e0 : Cut2 := startC 96 [(.rdi, 24)] ["free"] 0 [1]

/-- It, the header's words known. -/
def e1 : Cut2 := lrn e0 1 [0, 8, 16]

/-- The header's words (30 to 32), and the header's address in the frame. -/
def hdW : List Write := argWs 0 30 3 ++ [⟨0, 32, 8, .ptr 1 0⟩]

/-- The loop's head, before the first form, and its end. -/
def hd : Cut2 := cut e0 96 30 0 false [(.rbx, .var 31), (.rbp, .label "free"), (.r14, .lit 0)]
  (hdW ++ [⟨0, 16, 8, .var 31⟩, ⟨0, 40, 8, .var 32⟩])
def fin : Cut2 := cut e0 96 225 0 false [(.rbx, .var 31)] hdW

/-- The header's words at the entry. -/
def σe : List (Nat × Sym) := [(30, .load 1 0 8), (31, .load 1 8 8), (32, .load 1 16 8)]

sym_walk wE := run code (jumpTable code) [30, 225] e1.i e1.S

theorem ckE0 : toOk 96 3 [] e1 fin σe wE.S0 = true := by decide +kernel

theorem ckE1 : toOk 96 3 [] e1 hd σe wE.S1 = true := by decide +kernel

theorem ckF : endCk code [30, 225] 96 3 [] fin (.var 30) (.var 31) = true := by decide +kernel

theorem ckX : fixOk 96 3 [] hd fin (fun _ ↦ true) = true := by decide +kernel

theorem ckRs : rsOk 96 3 fin = true := by decide +kernel

/-- The header's ghosts. -/
def Hd (cap : Nat) (p : BitVec 64) (n : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat = cap ∧ g 31 = p ∧ (g 32).toNat = n

end

public section

variable [Host] {rt : Runtime} {S Sr k cap : Nat} {σ0 : RtState} {m : MachineData} {gv r0 h : List Blk} {p : BitVec 64}
  {fs : List FormRs} {g : Nat → BitVec 64} {st : MachineState}

/-- **The loop**, from its head: each form's tree is freed. -/
theorem loop_at (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 96 ≤ S)
    (C : (Pm.mk rt S 96 σ0 m [] gv r0).Ok) (hn : 0 < fs.length) (hcap : fs.length ≤ cap)
    (hA : AtO (Pm.mk rt S 96 σ0 m [] gv r0) k 3 [] hd (fun _ ↦ h ++ bufB p 24 cap)
      (fun g d ↦ Hd cap p fs.length g ∧ ArrAt FormE 24 d p fs h) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ AtO (Pm.mk rt S 96 σ0 m [] gv r0) k 3 [] fin (fun _ ↦ bufB p 24 cap)
      (fun g _ ↦ Hd cap p fs.length g ∧ True) g st2) st := by
  obtain ⟨-, σ, H⟩ := hA.p
  rw [show blks 3 hd g = [] from rfl] at H
  obtain ⟨hG, hE⟩ := H.box _ fun _ _ _ ↦ rfl
  obtain ⟨g1, g2, g3⟩ := id hG
  obtain ⟨ns, rfl, n1, n2⟩ := forms_of_arr hE
  have s1 : S ≤ (rspOf m).toNat := C.stack.1
  have s2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := C.stack.2.1
  have s3 : 96 ≤ S := C.stack.2.2.1
  have s4 : (rspOf m - 96#64).toNat = (rspOf m).toNat - 96 := C.stack.2.2.2
  -- the virtual state at the loop's call
  let rg := ((m.regs.set64 .rsp (rspOf m - 96#64 + 80#64)).set64 .rdi p).set64 .rsi (g 32)
  let v : MachineData := { st.data with regs := rg.set64 .rcx (reg m .rdi) }
  let y : Pm := Pm.mk rt S 16 σ0 m [] gv r0
  have Cy : y.Ok := ⟨C.pre, by show 16 ≤ S; omega, C.df, C.live, C.wl, C.gv⟩
  have hby : rspOf v = y.base := by
    show rspOf m - 96#64 + 80#64 = rspOf m - 16#64
    generalize rspOf m = x
    bv_omega
  have hvn : (rspOf v).toNat = (rspOf m).toNat - 16 := by
    rw [hby]
    exact toNat_sub_of_le (by show 16 ≤ (rspOf m).toNat; omega)
  have Hy : HeldO y (ns.flatMap formBlocks ++ bufB p 24 cap) [] (fun _ ↦ True) σ v :=
    ⟨H.df, H.hole, H.frame, H.live, H.new, opIn_nil, fun _ _ ↦ trivial⟩
  have hSy : S - 16 + y.F ≤ y.S := by show S - 16 + 16 ≤ S; omega
  have hcz : cap ≠ 0 := by omega
  have hc : CallOk rt (S - 16) σ [(reg v .rdi, 24 * fs.length)] (ns.flatMap formBlocks) v := by
    have hb := Hy.block (b := (p, 24 * cap)) (List.mem_append_right _ (mem_bufB (Nat.pos_of_ne_zero hcz)))
    have hnw : p.toNat + 24 * cap < 2 ^ 64 := (Hy.apart.2.2 _ hb).2.2.2.2.2
    refine Hy.callOk (rest := bufB p 24 cap) Cy hby hSy .rfl (fun b hb ↦ ?_) (List.pairwise_singleton _ _)
    rw [List.mem_singleton] at hb
    subst hb
    refine ⟨by show 0 < 24 * fs.length; omega, by show p.toNat + 24 * fs.length ≤ _; omega, fun a ha ↦ ?_⟩
    have hin : InRegions (bufB p 24 cap) a := by
      refine ⟨_, mem_bufB (Nat.pos_of_ne_zero hcz), ?_⟩
      have ha : InRange p (24 * fs.length) a := ha
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at ha
      show InRange p (24 * cap) a
      exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
    exact ⟨.inr hin, fun h ↦ (Cy.stack_byte (Cy.callee_stack hby hSy h)).2.1
      (Hy.block_byte (inRegions_append.mpr (.inr hin))).2.2.2⟩
  have hr0 : rsOk 96 3 hd = true := by decide
  have hb0 : (hd.envAt k g st.data).base 0 = rspOf m - 96#64 := Env.base_eq (env := hd.envAt k g st.data) (hA.reg0 hr0)
  have hvb : rspOf v - 80#64 = rspOf m - 96#64 := BitVec.add_sub_cancel _ _
  have key : ∀ w ∈ hd.words, w.r = 0 → w.n = 8 → ∀ i < 8, st.data.dmem.get? (rspOf m - 96#64 + BitVec.ofNat 64
      (w.off + i)) = some (Sym.byteOf (w.v.eval (hd.envAt k g st.data)) i) := fun w hw hr hn i hi ↦ by
    have := hA.m.known w hw i (hn ▸ hi)
    rw [hr, hb0] at this
    exact this
  have ev : ∀ {x y : BitVec 64} {i : Nat}, x = y → some (Sym.byteOf x i) = some (Sym.byteOf y i) := fun h ↦ h ▸ rfl
  have hreg := hA.fixed.regs
  have hb1 : (hd.envAt k g st.data).base 1 = g 5 := rfl
  have hp1 : (Sym.ptr 1 0).eval (hd.envAt k g st.data) = reg m .rdi := by
    show (hd.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact (BitVec.add_zero _).trans (hreg .rdi)
  have h80 : word v.dmem (rspOf v) = reg m .r15 := word_of_bytes fun i hi ↦ by
    have := key ⟨0, 80, 8, .var 15⟩ (by decide) rfl rfl i hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this.trans (ev (hreg .r15))
  have hVW : VW v v.dmem := fun q hq i hi ↦ by
    rw [hvb]
    simp only [vW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (key ⟨0, 80, 8, .var 15⟩ (by decide) rfl rfl i hi).trans (ev ((hreg .r15).trans h80.symm))
    · exact (key ⟨0, 72, 8, .var 14⟩ (by decide) rfl rfl i hi).trans (ev (hreg .r14))
    · exact (key ⟨0, 64, 8, .var 13⟩ (by decide) rfl rfl i hi).trans (ev (hreg .r13))
    · exact (key ⟨0, 56, 8, .var 12⟩ (by decide) rfl rfl i hi).trans (ev (hreg .r12))
    · exact (key ⟨0, 48, 8, .var 1⟩ (by decide) rfl rfl i hi).trans (ev (hreg .rbx))
    · exact (key ⟨0, 16, 8, .var 31⟩ (by decide) rfl rfl i hi).trans (ev g2)
    · exact (key ⟨0, 32, 8, .ptr 1 0⟩ (by decide) rfl rfl i hi).trans (ev hp1)
    · exact (key ⟨0, 40, 8, .var 32⟩ (by decide) rfl rfl i hi).trans rfl
  have hsp : reg st.data .rsp = rspOf v - 80#64 + 8#64 := by
    rw [hvb, ← hb0]
    exact hA.m.regs .rsp _ rfl
  refine (loop_call (S := S - 16) (v := v) hp hfree (by omega) hc g3 n1 n2 hn hA.pc rfl rfl hsp (hA.m.regs .rbp _ rfl)
    ((hA.m.regs .rbx _ rfl).trans g2) (hA.m.regs .r14 _ rfl) hVW).mono fun st2 ⟨a1, a2, a3, a4, σ2, E⟩ ↦ ?_
  have H2 := Hy.call (bl' := bufB p 24 cap) (P' := fun _ ↦ True) Cy hby hSy E (fun _ h ↦ h.elim) .rfl .rfl
    (fun _ h ↦ (inRegions_nil h).elim) fun _ _ _ ↦ trivial
  have hkeep : ∀ a, ¬ (Pm.mk rt S 96 σ0 m [] gv r0).Src a → ¬ scratch v (S - 16) a →
      st2.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 ↦
    E.frame.get_eq (fun h ↦ h1 (H.own h)) (fun h ↦ h.elim h2 id)
      (fun h ↦ h1 (H.block_byte (inRegions_append.mpr (.inl h))).2.2.2) (H.kept h1)
  have hfx : ∀ r < 3, ∀ b n, (hd.regions g)[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, ¬ (Pm.mk rt S 96 σ0 m [] gv r0).Out (b + BitVec.ofNat 64 i) := fun r hr b n hb ↦
    (hA.fixed_region (B := fin) (fix := fun _ ↦ true) hr0 ckX (g' := g) (fun _ _ ↦ rfl) hr).2 b n hb
  -- the two regions besides the frame
  have hoff : ∀ r b n, r = 1 ∨ r = 2 → (hd.regions g)[r]? = some (b, n) → ∀ i < n,
      st2.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i) :=
      fun r b n hr hb i hi ↦ by
    obtain ⟨-, hw, ho⟩ := hfx r (by omega) b n hb
    have hdj := hA.wf.disjointOf 0 r (rspOf m - 96#64) b 104 n (show 0 ∉ [1, 2] by decide) (by omega) (hA.reg0 hr0) hb
    have ho := ho i hi
    unfold NoWrap at hw
    have hai : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    refine hkeep _ (fun h ↦ ho (.inl h)) fun h ↦ ho (.inr ?_)
    rw [scratch_iff (by omega), hvn, hai] at h
    show InRange (rspOf m - BitVec.ofNat 64 S) (S - 96) _
    rw [inRange_num (toNat_sub_of_le s1) (by omega), hai]
    omega
  -- the frame above the loop's
  have hup : ∀ o, 88 ≤ o → o < 104 → st2.data.dmem.get? (rspOf m - 96#64 + BitVec.ofNat 64 o) =
      st.data.dmem.get? (rspOf m - 96#64 + BitVec.ofNat 64 o) := fun o h1 h2 ↦ by
    have hao : (rspOf m - 96#64 + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 96 + o := by
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), s4]
    refine hkeep _ (C.stack_byte ?_).2.1 fun h ↦ ?_
    · rw [scratchRet_iff s1 s2, hao]
      show _ ∧ _
      omega
    · rw [scratch_iff (by omega), hvn, hao] at h
      omega
  refine AtO.mk (σ := σ2) C ⟨H2.df, H2.hole, H2.frame, H2.live, H2.new, opIn_nil, fun _ _ ↦ ⟨hG, trivial⟩⟩ a1 hA.fixed
    (Cut2.match_of (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      fun _ h ↦ nomatch h) ckRs (fun _ h ↦ nomatch h) (show (0, 0, 96) ∈ fin.dirty by decide)
    (fun _ h ↦ (inRegions_nil h).elim) hfx
    fun r r2 b b2 n n2 _ _ hro hne h1 h2 ↦ hA.wf.disjointOf r r2 b b2 n n2 hro hne h1 h2
  · simp only [fin, cut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine a2.trans ?_
      rw [hvb, ← hb0]
      rfl
    · exact a3.trans g2.symm
  · have hfr : ∀ o x, (o, x) ∈ vW v → ∀ {y : BitVec 64}, y = x → ∀ i < 8, st2.data.dmem.get? ((hd.envAt k g
        st.data).base 0 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf y i) := fun o x hm y e i hi ↦ by
      rw [hb0, ← hvb, e]
      exact a4 _ hm i hi
    have hrg : ∀ w ∈ hd.words, ∀ b n, w.r = 1 ∨ w.r = 2 → (hd.regions g)[w.r]? = some (b, n) → w.off + w.n ≤ n →
        ∀ i < w.n, st2.data.dmem.get? ((hd.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (Sym.byteOf (w.v.eval (hd.envAt k g st.data)) i) := fun w hw b n hr hb hn i hi ↦ by
      have hk := hA.m.known w hw i hi
      rw [Env.base_eq (env := hd.envAt k g st.data) hb] at hk ⊢
      rw [hoff w.r b n hr hb _ (by omega)]
      exact hk
    have htop : ∀ w ∈ hd.words, w.r = 0 → w.n = 8 → 88 ≤ w.off → w.off ≤ 96 → ∀ i < 8, st2.data.dmem.get? ((hd.envAt k g
        st.data).base 0 + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (hd.envAt k g st.data)) i) :=
      fun w hw hr hn h1 h2 i hi ↦ by
        rw [hb0, hup _ (by omega) (by omega)]
        exact key w hw hr hn i hi
    have hw' : w ∈ [⟨0, 96, 8, .var 16⟩, ⟨2, 0, 8, .label "free"⟩, ⟨0, 88, 8, .var 7⟩, ⟨0, 80, 8, .var 15⟩,
        ⟨0, 72, 8, .var 14⟩, ⟨0, 64, 8, .var 13⟩, ⟨0, 56, 8, .var 12⟩, ⟨0, 48, 8, .var 1⟩, ⟨1, 0, 8, .var 30⟩,
        ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 8, .var 32⟩, (⟨0, 32, 8, .ptr 1 0⟩ : Write)] := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact htop _ (by decide) rfl rfl (by decide) (by decide) i hi
    · exact hrg _ (by decide) _ _ (.inr rfl) rfl (by decide) i hi
    · exact htop _ (by decide) rfl rfl (by decide) (by decide) i hi
    · exact hfr 80 _ (List.mem_of_getElem? (i := 0) rfl) ((hreg .r15).trans h80.symm) i hi
    · exact hfr 72 _ (List.mem_of_getElem? (i := 1) rfl) (hreg .r14) i hi
    · exact hfr 64 _ (List.mem_of_getElem? (i := 2) rfl) (hreg .r13) i hi
    · exact hfr 56 _ (List.mem_of_getElem? (i := 3) rfl) (hreg .r12) i hi
    · exact hfr 48 _ (List.mem_of_getElem? (i := 4) rfl) (hreg .rbx) i hi
    · exact hrg _ (by decide) _ _ (.inl rfl) rfl (by decide) i hi
    · exact hrg _ (by decide) _ _ (.inl rfl) rfl (by decide) i hi
    · exact hrg _ (by decide) _ _ (.inl rfl) rfl (by decide) i hi
    · exact hfr 32 _ (List.mem_of_getElem? (i := 6) rfl) hp1 i hi
  · exact hA.m.labels q.1 q.2 (by
      have hq' : q ∈ [(gotLabel "free", 2)] := hq
      rw [List.mem_singleton] at hq'
      subst hq'
      decide)

/-- **`drop_glue::<Vec<Form>>`** frees the trees of the forms and the buffer. -/
theorem vecFormsTo {Stp : MachineState → Prop} (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 96 ≤ S)
    (fs : List FormRs) (hb : List Blk) :
    CTo Stp rt S vecFormsLabel (fun m ↦ [(reg m .rdi, 24)]) (fun _ ↦ []) hb
      (fun _ m ↦ RowE m.dmem (reg m .rdi) fs hb) fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, cap, p, ⟨w1, w2, w3⟩, hok, h, e, hE⟩
  subst e
  rw [show Kraken.label! vecFormsLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := CallOk.pm (objs := [(.rdi, 24)]) (F := 96) (wl := []) hc (by omega) fun _ h ↦ nomatch h
  have hob : ObjOk (Pm.mk rt S 96 σ m [] (h ++ bufB p 24 cap) r0) [(.rdi, 24)] [] :=
    CallOk.obj (objs := [(.rdi, 24)]) hc fun _ h ↦ nomatch h
  have hloc : Loc (h ++ bufB p 24 cap) [] fun d ↦ ArrAt FormE 24 d p fs h := loc_arr0 formE_movable hok.1
  have hA := AtO.start (k := k) (syms := ["free"]) (ret := 0) (ro := [1]) (cs := []) (bd := [])
    (P := fun _ d ↦ True ∧ ArrAt FormE 24 d p fs h) C hob (by simp [runtimeSyms]) (by simp [CstOk]) (by simp)
    (by show 8 ≤ 96; decide) fun d' hd ↦ ⟨trivial, hloc _ _ (fun a ha _ ↦ hd a ha) hE⟩
  have hA := AtO.lrn hA 1 [0, 8, 16] (b := reg m .rdi) (n := 24) (congrArg (fun x ↦ some (x, 24)) (hA.fixed.regs .rdi))
    (by decide)
  have hb1 : (e1.envAt k (startG (Pm.mk rt S 96 σ m [] (h ++ bufB p 24 cap) r0) ["free"] []) m).base 1 = reg m .rdi :=
    hA.fixed.regs .rdi
  have l0 := load_of (o := 0) hb1 (by rw [show off (reg m .rdi) 0 = reg m .rdi from BitVec.add_zero _]; exact w1)
  have l8 := BitVec.eq_of_toNat_eq (load_of (o := 8) hb1 w2)
  have l16 := load_of (o := 16) hb1 w3
  have hG : Hd cap p fs.length (gOf σe (e1.envAt k (startG (Pm.mk rt S 96 σ m [] (h ++ bufB p 24 cap) r0) ["free"] [])
      m)) := ⟨l0, l8, l16⟩
  have hSr' : Sr ≤ S := by omega
  have done : ∀ {g st}, AtO (Pm.mk rt S 96 σ m [] (h ++ bufB p 24 cap) r0) k 3 [] fin (fun _ ↦ bufB p 24 cap)
      (fun g _ ↦ Hd cap p fs.length g ∧ True) g st → Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = retOf m ∧
        rspOf st2.data = rspOf m + 8#64 ∧ ∃ σ2 came, Eff rt S σ σ2 (InRegions []) (h ++ bufB p 24 cap) came m st2.data ∧
          came = []) ∨ Stp st2) st := fun {g st} hB ↦ by
    have hg := (AtO.fact hB).1
    exact (end_free (Q := fun _ ↦ True) hp C hfree hSr' ckF hB hg.1 hg.2.1).mono fun st2 ⟨a1, a2, σ2, E⟩ ↦
      .inl ⟨a1, a2, σ2, [], E, rfl⟩
  refine At2.walk hp hA (cuts := [30, 225]) (jt := jumpTable code) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- no form
    have hn : fs.length = 0 := (null_nat hcd.1 l16).mpr rfl
    have hfs : fs = [] := List.length_eq_zero_iff.mp hn
    subst hfs
    have hh : h = [] := hE
    subst hh
    exact done (AtO.wk (go_edge (G' := Hd cap p 0) (bl' := bufB p 24 cap) C hA hm hpc ckE0 (fun _ ↦ rfl) .rfl hloc hG)
      fun _ h ↦ ⟨h.1, trivial⟩)
  · have hn : 0 < fs.length := Nat.pos_of_ne_zero fun h0 ↦
      absurd ((null_nat hcd.1 l16).mp h0) Bool.false_ne_true
    have hB := go_edge (B := hd) (G' := Hd cap p fs.length) C hA hm hpc ckE1 (fun _ ↦ rfl) .rfl hloc hG
    exact Eventually.bind (loop_at hp hfree hSr C hn hok.1 hB) fun st2 h ↦ done h

end

#guard_axioms vecFormsTo

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
