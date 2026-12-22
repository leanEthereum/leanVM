/-
  LeanVM.Compiler.Check.Complete.Frame.Closing

  The check of a call that closes its block is right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.CallIf

/-!
# A call that closes its block

`closing_spec`: `closingC` is right on the block `[callIf c f args, return []]`, for a tail call (`callIf` placed as a
call with this frame's header) and for a registered loop helper's call into the next frame of its run (`loopNext`).

It is a statement about the block. A closing call that is taken is the frame's return, and a statement of its own that
falls through has no return to give: `StmtSpec` is false of it.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

variable {κ₀ : ℕ}

/-- The check `ck` of the block `ss` is right: `StmtSpec` for a block, its first definable instructions drained. -/
def BlockSpec (ck : Env → CSt → List PStmt → Option Res) (ss : List Stmt) : Prop :=
  ∀ {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
    {ctx : Compiler.Ctx} {e : Env} {I : Inst}, SiteOK Γ Ag cl ctx e I →
    ∀ st ps r Φ tl i₀ pos, ck e st ps = some r → Inv I st Φ → Pre Γ Ag cl I ps ss (walk I.σ ss) i₀ pos →
      Post Γ Ag cl ctx e I Φ ps r ss tl (walk I.σ ss) i₀ pos

variable {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st : CSt} {Φ : PF}

/-- `endC` is the walk of the block `[return []]`. -/
theorem endC_ckL {ps : List PStmt} {r : Res} (h : endC e st ps = some r) :
    r = .ret ∧ e.id ≠ 1 ∧ ckL e [.ret []] st ps = some r := by
  unfold endC at h
  split at h
  · next h1 one ps1 hd =>
    rw [Bool.cond_eq_ite] at h
    split at h
    · next hb =>
      cases h
      have hb1 := hb
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false] at hb1
      refine ⟨rfl, hb1.1, ?_⟩
      rw [ckL, hd, ckS.eq_def]
      dsimp only [closeS, openAt, defsOf, joinVs]
      rw [atRun, Bool.and_true, hb]
      rfl
    · cases h
  · cases h

theorem constIn_ok {x : ℕ × ℕ × ℕ × ℕ} : ∀ {l : List (ℕ × ℕ × ℕ × ℕ)}, constIn x l = true → x ∈ l
  | [], h => by cases h
  | y :: ys, h => by
    rw [constIn, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x1, x2, x3, x4⟩ := x
      obtain ⟨y1, y2, y3, y4⟩ := y
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (constIn_ok h)

theorem constsIn_ok {kcs : List (ℕ × ℕ × ℕ × ℕ)} : ∀ {l : List (ℕ × ℕ × ℕ × ℕ)}, constsIn kcs l = true →
    ∀ x ∈ l, x ∈ kcs
  | [], _, _, hx => nomatch hx
  | y :: ys, h, x, hx => by
    rw [constsIn, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact constIn_ok h.1
    · exact constsIn_ok h.2 x hx

/-- **The words of a loop helper's call into the next frame of its run.** -/
theorem loopNext_words (hS : SiteOK Γ Ag cl ctx e I) (hi : Inv I st Φ) {c : V} {f : FnId} {args : List V}
    {h : List LHint} {nfp entry oc one : ℕ} {las : List ℕ} {cs0 : List (ℕ × ℕ × ℕ × ℕ)} {i₀ pos : ℕ} {tl : List Stmt}
    (hreg : e.reg f = true) (hframe : Γ.frame = I.size) (hlh : I.loopH = true)
    (hcs0 : ∀ x ∈ cs0, ∃ y ∈ constsOf ctx.loops f, x = (y.1, limbsOf y.2))
    (hu : ∀ v ∈ c :: args, v ∉ I.tmps) (hcK : IsInK (I.σ c))
    (hcl : cl[i₀]? = some ⟨f, args, [], decide (I.σ c ≠ 0)⟩)
    (fn : Φ nfp = some (ofK (addressOfIndex (I.fp + I.size)))) (fe : Φ entry = some (I.kw (.entry f)))
    (fc : Φ oc = some (I.σ c)) (fo : Φ one = some 1) (hla : las.length = args.length)
    (ha : ∀ k (hk : k < las.length) (hk1 : k < args.length), Φ las[k] = some (I.σ args[k]))
    (hP : PremW I ctx) (hlast : i₀ + 1 = I.kf.length)
    {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) {σ' : Val} (hσ : I.Same σ') {kh : ℕ → E × E} {cs : List Stmt} {ks : List (ℕ × ℕ)}
    {next : List Stmt → List (ℕ × ℕ) → Prop} {kj : List (ℕ × ℕ) → E → E → Prop} {kret khalt : Prop}
    (hcs : ctrlSplit cs = some (.callIf c f args, tl))
    (hks : KsAt cl I.kf kh i₀ [⟨f, args, [], decide (I.σ c ≠ 0)⟩] [I.hdr] ks) (hnext : next tl (ks.drop 1))
    (hkr : kret) :
    wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl [.loopNext h f nfp entry oc one las cs0] cs pos ks next kj
      kret khalt := by
  have hE := hS.toEnvOK
  obtain ⟨kfp, ks', rfl, hkf, hkh⟩ := ksAt_one hks
  have hnext1 : next tl ks' := hnext
  have hrd := hS.rds Ψ σ' kh
  have hkfp : kfp = I.fp + I.size := by
    refine hP.2 hlh kfp ?_
    rw [List.getLast?_eq_getElem?, ← hlast, Nat.add_sub_cancel]
    exact hkf
  rw [← hkfp] at fn
  have hσc : σ' c = I.σ c := hσ c (hu c List.mem_cons_self)
  have hfc := hi.fwd fc hΨ σ' kh
  have hfe := hi.fwd fe hΨ σ' kh
  have hfn := hi.fwd fn hΨ σ' kh
  have hfo := hi.fwd fo hΨ σ' kh
  have hfe1 := hfe.trans ((hS.hkw _).trans (hS.hent f))
  have hsz : ∀ {n w}, Φ n = some w → n < I.size := fun hn => (hi.dom _ _ hn).2.2.1
  have hargs1 : ∀ k (hk : k < las.length) (hk1 : k < args.length), las[k] < I.size ∧
      fwd I.hdr ⟨patchT I Ψ σ', kh⟩ las[k] = σ' args[k] := fun k hk hk1 =>
    ⟨hsz (ha k hk hk1), (hi.fwd (ha k hk hk1) hΨ σ' kh).trans
      (hσ _ (hu _ (List.mem_cons_of_mem _ (List.getElem_mem _)))).symm⟩
  have hadr : ∀ x, I.fp + (Γ.frame + x) = kfp + x := fun x => by rw [hframe, hkfp]; omega
  have hkid := fun κ L hL => hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl hkf
  simp only [wLc, wS, hcs]
  refine ⟨fun κ L hL => (hrd κ L hL _ (hsz fn)).trans (congrArg some hfn),
    loopPre_segW hrd hE.two (hsz fe) (hsz fn) (hsz fo) hfo (hfe.trans (hS.hkw _))
    (fun k hk _ => ⟨(hargs1 k hk (hla ▸ hk)).1, fun κ L hL => by
      rw [(hargs1 k hk (hla ▸ hk)).2, hadr]
      exact (hkid κ L hL).2.2.1 k (hla ▸ hk)⟩)
    (fun k hk c0 c1 c2 hl κ L hL => by
      obtain ⟨y, hy, hyx⟩ := hcs0 _ (mem_of_lookup hl)
      simp only [Prod.mk.injEq] at hyx
      obtain ⟨rfl, hcc⟩ := hyx
      have hw : Core.word c0 c1 c2 = y.2 := by
        have h := word_limbsOf y.2
        rwa [← hcc] at h
      have h1 := (hkid κ L hL).2.2.1 y.1 (hla ▸ hk)
      have h2 := (hkid κ L hL).2.2.2.2.2 y hy (hla ▸ hk)
      rw [hadr, hw, show argBase + y.1 = 2 + y.1 from rfl, h1]
      exact congrArg some h2)
    (fun κ L hL => by
      rw [hfn, hadr]
      have := (hkid κ L hL).2.2.2.1 (hS.hreg f hreg)
      simpa [hla, argBase] using this)
    (fun κ L hL => by
      have := hkid κ L hL
      rw [hkh] at this
      rw [hadr, hadr]
      exact ⟨by simpa [fwd] using this.2.1, by simpa [fwd] using this.1⟩),
    jw_of hrd (hsz fc) (hsz fe) (hsz fn) (by rw [hfc]; exact hcK) (by rw [hfe1]; exact isInK_ofK _)
      (by rw [hfn]; exact isInK_ofK _) (fun h0 => ⟨fun ht => ht (by rw [hσc, ← hfc]; exact h0), hnext1⟩) fun h0 => ?_⟩
  have hc0 : I.σ c ≠ 0 := fun h => h0 (hfc.trans h)
  exact ⟨show σ' c ≠ 0 by rw [hσc]; exact hc0, ⟨⟨_, hcl, rfl, by simp [hc0]⟩, hfe1, hfn, hkh⟩, hkr⟩

/-- **A closing call, then the `return`**: from the words of the call given the frame's return, those of the block. -/
theorem closing_post (hS : SiteOK Γ Ag cl ctx e I) {c : V} {f : FnId} {args : List V} {blk ps : List PStmt} {r : Res}
    {tl : List Stmt} {i₀ pos : ℕ} {Φ1 : PF} (hp : Pre Γ Ag cl I (blk ++ ps) [.callIf c f args, .ret []]
      (.ret (callIfEs I.σ c f args) []) i₀ pos) (hend : endC e st ps = some r) (l1 : Le Φ Φ1) (i1 : Inv I st Φ1)
    (hg : ∀ v ∈ c :: args, Good I Φ1 v)
    (hW : BlkWK Γ I ctx Ag cl (Ext Φ1) blk [.callIf c f args] ([.ret []] ++ tl) (.fall (callIfEs I.σ c f args)) i₀
      pos) :
    Post Γ Ag cl ctx e I Φ (blk ++ ps) r [.callIf c f args, .ret []] tl (.ret (callIfEs I.σ c f args) []) i₀ pos := by
  obtain ⟨rfl, hid, hck⟩ := endC_ckL hend
  have hwr : walk I.σ [.ret []] = .ret [] [] := by simp [walk, walk1, Out.seq]
  have h2 := block_cons hS (stmt_ret hS []) (block_nil hS) (fun _ _ _ _ _ _ _ h => by simp [closeS] at h)
    (fun _ _ _ _ _ _ _ _ _ _ h => by simp [openAt] at h) st ps .ret Φ1 tl
    (i₀ + (calls (callIfEs I.σ c f args)).length) (pos + blockSize blk) hck i1 (by
      rw [hwr]
      have hd := hp.drained
      exact ⟨fun v hv => by simp [Stmt.usesList, Stmt.uses] at hv, fun v hv => by simp [Stmt.tmpsList, Stmt.tmps] at hv,
        (fun h => nomatch h), fun _ h => (nomatch h), fun j hj => absurd hj (Nat.not_lt_zero _), hd.ops, hd.fills⟩)
  rw [hwr] at h2
  obtain ⟨blk2, ps2, Φ2, rfl, l2, b2, -, -, -, d2⟩ := h2
  refine ⟨blk ++ blk2, ps2, Φ2, by rw [List.append_assoc], l1.trans l2, ?_, fun v hv => (hg v ?_).mono l2,
    fun _ h => (nomatch h), fun es vs he _ k hk => ?_, d2⟩
  · have := BlkWK.append_ret (hW.mono (ext_le l2)) b2 rfl
    rwa [List.append_nil] at this
  · refine pathVals_callIf (σ := I.σ) (f := f) v ?_
    simpa [pathVals, outEs, retVals, pathSels, sels1, walk1] using hv
  · cases he; exact absurd hk (Nat.not_lt_zero _)

/-- The callee's header is this frame's. -/
theorem hsOk_hdr (hm : ctx.isMain = false) (bc : List Call) : HsOk I ctx bc [I.hdr] :=
  ⟨fun hk h hh => by rw [List.mem_singleton.mp hh]; exact hk hm, fun j hj _ _ _ => by
    obtain rfl : j = 0 := by simp at hj; omega
    rfl⟩

/-- **A closing call and the `return` after it.** -/
theorem closing_spec (c : V) (f : FnId) (args : List V) :
    BlockSpec (closingC c f args) [.callIf c f args, .ret []] := by
  intro κ₀ Γ Ag cl ctx e I hS st ps r Φ tl i₀ pos hc hi hp
  have hE := hS.toEnvOK
  have hw : walk I.σ [.callIf c f args, .ret []] = .ret (callIfEs I.σ c f args) [] := by
    simp [walk, walk1, Out.seq, Out.pre, callIfEs]
  rw [hw] at hp ⊢
  obtain ⟨hu, hcK, hcl⟩ := hp.callIf hS (es := []) (by simp [outEs])
  have hmain : ∀ {st ps r}, endC e st ps = some r → ctx.isMain = false := fun h => by
    rw [hS.hmain]; simpa using (endC_ckL h).2.1
  unfold closingC at hc
  split at hc
  · -- a tail call
    next h s ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      rw [Bool.and_eq_true] at hb
      obtain ⟨htail, hsite⟩ := hb
      have hm := hmain hc
      obtain ⟨Φ1, l1, i1, hcal, hrets, hloop, fn, fe, fc, hla, ha, hg⟩ := siteC_ok hE hi hsite (I.kf.getD i₀ 0)
      refine closing_post (blk := [.call h s]) hS hp hc l1 i1 hg ?_
      refine blkWK_ops_ctl (ops := []) hS.hok [I.hdr] (by simp [outEs, calls_callIf]) (hsOk_hdr hm _)
        (fun _ h => nomatch h) fun _ _ Ψ hΨ σ' hσ kh cs ks next kj kret khalt _ hcs hks hk hKr => ?_
      simp only [outEs, calls_callIf] at hks
      have hk1 := hk _ rfl
      rw [calls_callIf] at hk1
      exact callIf_words hS i1 hcal hrets hloop hu hcK hcl fn fe fc hla ha (by rw [htail]; rfl) hΨ hσ (by rw [hcs]; rfl)
        hks hk1 fun _ => by simpa [hm] using hKr
    · cases hc
  · -- the next frame of the run
    next h1 k h2 a b n ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hb
      obtain ⟨hf, hreg, hk, hn, hab⟩ := hb
      subst hf
      obtain ⟨hframe, hlh⟩ := hS.hframe hreg
      obtain ⟨Φ1, l1, i1, e1⟩ := hi.wr hE hk (I.kw .frameSize)
      obtain ⟨Φ2, l2, i2, e2⟩ := i1.wr hE hn (I.fpw * I.kw .frameSize)
      obtain ⟨ops, Φ3, hps, l3, i3, o3⟩ := drain_ok hE hS.kconst _ ps1 Φ2 i2
      generalize hst3 : (drain e ((st.wr k).wr n) ps1).1 = st3 at hc i3
      generalize hps3 : (drain e ((st.wr k).wr n) ps1).2 = ps3 at hc hps
      unfold nextC at hc
      split at hc
      · next h3 g nfp entry oc one las cs0 ps4 =>
        rw [Bool.cond_eq_ite] at hc
        split at hc
        · next hb =>
          simp only [Bool.and_eq_true, Nat.beq_eq] at hb
          obtain ⟨rfl, rfl, hen, hone, hoc, hargs, hcs⟩ := hb
          have hm := hmain hc
          obtain ⟨Φ4, l4, i4, e4⟩ := i3.wr hE hen (I.kw (.entry e.id))
          have l24 := l3.trans l4
          have l14 := l2.trans l24
          have hc0 := atCell_ok hE i3 hoc
          obtain ⟨hla, ha⟩ := atCells_ok hE i3 args _ hargs
          have hfp : Φ4 nfp = some (ofK (addressOfIndex (I.fp + I.size))) := by
            rw [l24 _ _ e2, hS.hI.ksize hlh, Inst.fpw, ofK_gpow_add]
          have hOps : Ops I Φ4 (.op h1 (.set k .frameSize) :: .op h2 (.mul a b nfp) :: ops) := by
            refine Ops.cons (fun Ψ hΨ => i4.fw (l14 _ _ e1) hΨ) (Ops.cons (fun Ψ hΨ => ?_) (o3.mono l4))
            show Complete.fw I Ψ nfp = _
            rw [i4.fw (l24 _ _ e2) hΨ]
            rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
            · rw [i4.fw (l14 _ _ (l1 _ _ (isFp_ok hE hi ha))) hΨ, i4.fw (l14 _ _ e1) hΨ]
            · rw [i4.fw (l14 _ _ (l1 _ _ (isFp_ok hE hi hb))) hΨ, i4.fw (l14 _ _ e1) hΨ, mul_comm]
          have hsplit : PStmt.op h1 (.set k .frameSize) :: .op h2 (.mul a b nfp) :: ps1 =
              ((.op h1 (.set k .frameSize) :: .op h2 (.mul a b nfp) :: ops) ++
                [.loopNext h3 e.id nfp entry oc one las cs0]) ++ ps4 := by rw [hps]; simp
          rw [hsplit] at hp ⊢
          refine closing_post hS hp hc (l1.trans l14) i4 (fun v hv => ?_) ?_
          · rcases List.mem_cons.mp hv with rfl | hv
            · exact hc0.1.mono l4
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
              exact (ha j (hla ▸ hj) hj).1.mono l4
          · refine blkWK_ops_ctl hS.hok [I.hdr] (by simp [outEs, calls_callIf]) (hsOk_hdr hm _) hOps
              fun hP hKL Ψ hΨ σ' hσ kh cs ks next kj kret khalt _ hcs' hks hk hKr => ?_
            simp only [outEs, calls_callIf] at hks hKL
            have hk1 := hk _ rfl
            rw [calls_callIf] at hk1
            exact loopNext_words hS i4 hreg hframe hlh (fun x hx => hS.hkcs x (constsIn_ok hcs x hx)) hu hcK hcl hfp
              e4 (l4 _ _ hc0.2) (l4 _ _ (isOne_ok i3 hone)) hla (fun k hk hk1 => l4 _ _ (ha k hk hk1).2) hP hKL hΨ hσ
              (by rw [hcs']; rfl) hks hk1 (by simpa [hm] using hKr)
        · cases hc
      · cases hc
    · cases hc
  · cases hc

end
end LeanVM.Compiler.CheckC
