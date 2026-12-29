module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Loop
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Kit
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Ret
import ProverAsm.Heavy

/-!
# `drop_glue::<Vec<Form>>`: its loop as a call

`v` is a virtual state at the call of the loop: RSP is `80` above the frame's base, the slice is in RDI, its length in
RSI, the `Vec` in RCX. The memory is that of the loop's head, where the frame has the words `vW v`. `loop_call` takes a
machine at the head to the loop's end: the words are there, and what the loop did is an `Eff` from `v` to a state with
the registers of `v`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff frame_split inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.DropForms (dRel MemL entry entry_at g0 ctx lim_frame live_tree)
open ProverAsm.Bus.X64.LayoutOf.Fn (CallOk)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormVec4

set_option Elab.async false

@[expose] public section

/-- The words of the frame at the loop's head and at its end. -/
def vW (v : MachineData) : List (Nat × BitVec 64) :=
  [(80, word v.dmem (rspOf v)), (72, reg v .r14), (64, reg v .r13), (56, reg v .r12), (48, reg v .rbx),
    (16, reg v .rdi), (32, reg v .rcx), (40, reg v .rsi)]

/-- They are in the memory `d`. -/
def VW (v : MachineData) (d : DataMem) : Prop :=
  ∀ q ∈ vW v, ∀ i < 8, d.get? (rspOf v - 80#64 + BitVec.ofNat 64 (q.1 + i)) = some (Sym.byteOf q.2 i)

/-- The loop's head, before the first form. -/
def vs : Cut2 := mk 30 [] [(.rbx, .var 5), (.r14, .lit 0)] false

end

public section

variable [Host] {rt : Runtime} {S Sr k : Nat} {σ : RtState} {fs : List FormRs} {ns : List (Option Node)}
  {v d d' : MachineData} {L : List Blk} {st : MachineState}

theorem memL_congr (h1 : d'.dmem = d.dmem) (h2 : d'.df = d.df) (h : MemL rt σ v ns L d) : MemL rt σ v ns L d' := by
  obtain ⟨F, a, b, ⟨σ2, σr, ⟨⟨c1, c2, c3⟩, c4, c5⟩, e, f⟩, g, i⟩ := h
  refine ⟨F, h2.trans a, b, ⟨σ2, σr, ⟨⟨h1 ▸ c1, h1 ▸ c2, h1 ▸ c3⟩, c4, c5⟩, e, f⟩, ?_, ?_⟩
  · unfold DyingNext.Keep at g ⊢
    rw [h1]
    exact g
  · unfold HoleKept at i ⊢
    rw [h1]
    exact i

/-- **The loop's head**, seen from the virtual call. -/
theorem at_head (hpre : DropFormsPre rt S σ fs ns v) (hS : 80 ≤ S) (h0 : 0 < fs.length)
    (hpc : st.pc = Host.addrOf (k + 30)) (hd : st.data.dmem = v.dmem) (hdf : st.data.df = v.df)
    (hrsp : reg st.data .rsp = rspOf v - 80#64 + 8#64) (hrbp : reg st.data .rbp = (Kraken.label! "free").toBitVec)
    (hrbx : reg st.data .rbx = reg v .rdi) (hr14 : reg st.data .r14 = 0) (hw : VW v v.dmem) :
    ∃ g, At2 k v 80 (Out 80 (ns.flatMap formBlocks) σ S v) (Hp σ v) f (DropForms.PF rt σ v fs ns) g st (dRel σ ns) := by
  have E := entry_at (k := k) hpre hS
  have hb : (entry.envAt k (g0 v) v).base 0 = rspOf v - 80#64 :=
    Env.base_eq (env := entry.envAt k (g0 v) v) (n := 88) (by rw [DropForms.entry_regions]; rfl)
  have hA : At2 k v 80 (Out 80 (ns.flatMap formBlocks) σ S v) (Hp σ v) vs
      (fun _ d ↦ MemL rt σ v ns (ns.flatMap formBlocks) d) (g0 v) st (dRel σ ns) := by
    refine ⟨hpc, E.fixed, ⟨E.wf.noWrap, fun r b n hb i hi ↦ ?_, E.wf.disjointOf⟩, Cut2.match_of (fun p hp ↦ ?_)
      (fun w hw' i hi ↦ ?_) (fun p hp ↦ ?_) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h),
      Kept.toRel (by rw [hd]; exact Kept.refl _), by rw [hd]; exact SameOutside.refl _ _, E.outer, E.born,
      memL_congr hd hdf ⟨[], E.p⟩⟩
    · show (st.data.dmem.get? _).isSome
      rw [hd]
      exact E.wf.mapped r b n hb i hi
    · simp only [vs, mk, keep0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · refine Eq.trans hrsp ?_
        rw [← hb]
        rfl
      · exact hrbp
      · exact hrbx.trans (E.fixed.regs .rdi).symm
      · exact hr14
    · rw [hd]
      simp only [vs, mk, pushW, localW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        Bool.false_eq_true, ↓reduceIte, List.append_nil] at hw'
      have key : ∀ (o : Nat) (x : BitVec 64), (o, x) ∈ vW v → ∀ i < 8,
          v.dmem.get? ((entry.envAt k (g0 v) v).base 0 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i) :=
        fun o x hm i hi ↦ by
          rw [hb]
          exact hw _ hm i hi
      have hr := E.fixed.regs
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (key 80 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) E.fixed.ret.symm)
      · exact (key 72 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) (hr .r14).symm)
      · exact (key 64 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) (hr .r13).symm)
      · exact (key 56 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) (hr .r12).symm)
      · exact (key 48 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) (hr .rbx).symm)
      · exact (key 16 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) (hr .rdi).symm)
      · exact (key 32 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) (hr .rcx).symm)
      · exact (key 40 _ (by simp [vW]) i hi).trans (congrArg (fun x ↦ some (Sym.byteOf x i)) (hr .rsi).symm)
      · exact E.m.known DropForms.gotW (by decide) i hi
    · simp only [vs, mk, List.mem_singleton] at hp
      subst hp
      exact E.m.labels _ _ (by decide)
  exact ⟨_, to_form hpre hS hA (by decide) hA.m hpc (x := .lit 0) (lim := []) (by heavy_decide) (by heavy_decide)
    (by heavy_decide) (by decide) rfl h0 hA.p⟩

/-- **The loop as a call.** -/
theorem loop_call (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hc : CallOk rt S σ [(reg v .rdi, 24 * fs.length)] (ns.flatMap formBlocks) v)
    (h1 : (reg v .rsi).toNat = fs.length) (h2 : ns.length = fs.length)
    (h3 : ∀ i (h : i < fs.length) (h' : i < ns.length), FormAt v.dmem (off (reg v .rdi) (24 * i)) fs[i] ns[i])
    (h0 : 0 < fs.length) (hpc : st.pc = Host.addrOf (k + 30)) (hd : st.data.dmem = v.dmem) (hdf : st.data.df = v.df)
    (hrsp : reg st.data .rsp = rspOf v - 80#64 + 8#64) (hrbp : reg st.data .rbp = (Kraken.label! "free").toBitVec)
    (hrbx : reg st.data .rbx = reg v .rdi) (hr14 : reg st.data .r14 = 0) (hw : VW v v.dmem) :
    Eventually (step1 Host.exe) (fun st2 ↦ st2.pc = Host.addrOf (k + 225) ∧
      reg st2.data .rsp = rspOf v - 80#64 + 8#64 ∧ reg st2.data .rbx = reg v .rdi ∧ VW v st2.data.dmem ∧
      ∃ σ2, Eff rt S σ σ2 (fun _ ↦ False) (ns.flatMap formBlocks) [] v { st2.data with regs := v.regs }) st := by
  have hpre := formsPre hc h1 h2 h3
  have hS : 80 ≤ S := by omega
  obtain ⟨g, hA⟩ := at_head hpre hS h0 hpc hd hdf hrsp hrbp hrbx hr14 hw
  refine (loop_done hp hfree hSr hpre hA).mono fun st2 ⟨g, hB⟩ ↦ ?_
  have hC := ctx hpre hS
  have h17 : g 17 = rspOf v - 80#64 := by
    rw [← hB.fixed.base]
    exact (BitVec.add_sub_cancel _ _).symm
  have hb : (en.envAt k g st2.data).base 0 = rspOf v - 80#64 := h17
  have hr := hB.fixed.regs
  refine ⟨hB.pc, ?_, (hB.m.regs .rbx _ rfl).trans (hr .rdi), fun q hq i hi ↦ ?_, ?_⟩
  · rw [← hb]
    exact hB.m.regs .rsp _ rfl
  · have key : ∀ w ∈ en.words, w.r = 0 → w.n = 8 → ∀ i < 8,
        st2.data.dmem.get? (rspOf v - 80#64 + BitVec.ofNat 64 (w.off + i)) =
          some (Sym.byteOf (w.v.eval (en.envAt k g st2.data)) i) := fun w hw hr hn i hi ↦ by
      have := hB.m.known w hw i (hn ▸ hi)
      rw [hr, hb] at this
      exact this
    have ev : ∀ {x y : BitVec 64} {i : Nat}, x = y → some (Sym.byteOf x i) = some (Sym.byteOf y i) := fun h ↦ h ▸ rfl
    simp only [vW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (key ⟨0, 80, 8, .var 16⟩ (by decide) rfl rfl i hi).trans (ev hB.fixed.ret)
    · exact (key ⟨0, 72, 8, .var 14⟩ (by decide) rfl rfl i hi).trans (ev (hr .r14))
    · exact (key ⟨0, 64, 8, .var 13⟩ (by decide) rfl rfl i hi).trans (ev (hr .r13))
    · exact (key ⟨0, 56, 8, .var 12⟩ (by decide) rfl rfl i hi).trans (ev (hr .r12))
    · exact (key ⟨0, 48, 8, .var 1⟩ (by decide) rfl rfl i hi).trans (ev (hr .rbx))
    · exact (key ⟨0, 16, 8, .var 5⟩ (by decide) rfl rfl i hi).trans (ev (hr .rdi))
    · exact (key ⟨0, 32, 8, .var 2⟩ (by decide) rfl rfl i hi).trans (ev (hr .rcx))
    · exact (key ⟨0, 40, 8, .var 4⟩ (by decide) rfl rfl i hi).trans (ev (hr .rsi))
  · obtain ⟨F, hdf, hpF, ⟨σ2, σr, ⟨⟨hinv, hla, hgot⟩, hown, hth⟩, h4, h5⟩, -, hhole⟩ := hB.p
    have hpost : RtPostFree rt S σ σ2 (InRegions (ns.flatMap formBlocks)) v { st2.data with regs := v.regs } := by
      refine ⟨⟨fun _ _ ↦ rfl, fun p hp ↦ hB.kept.off p hp⟩, hinv, hla,
        hB.frame.mono fun p h ↦ ?_, fun p ho ↦ ?_, hgot, hth⟩
      · rcases h with h | h | h | h
        · exact .inr (.inl (lim_frame hpre hS hB (by decide) (by decide) h).2.2.2.2)
        · exact h.elim .inl fun h ↦ .inr (.inr (.inr h))
        · rcases out_scratch hC h with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      · rcases hown p ho with h | h | ⟨f, hf, hin⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨f, live_tree hpF (.inr hf), hin⟩)
    refine ⟨σ2, frame_split hpost (fun q h ↦ .inr h) (fun q h ↦ h) fun q h ↦ h.elim, fun _ _ ↦ rfl, hdf, hhole,
      ⟨σ2.live, h4.trans (List.Perm.append_left _ (by simpa using h5.symm)), .rfl⟩, fun _ h ↦ nomatch h⟩

end

#guard_axioms loop_call

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
