/-
  LeanVM.Guest.Memory.StaticVec

  The static weight checker on vectors of weights: one walk of a body checks a certificate per
  coordinate (`chkFnV`), not counting words.
-/

module

public import LeanVM.Guest.Memory.Static

/-!
# The checker on vectors

Several weights of one program (an instruction count per opcode) have certificates of one shape:
the same preconditions, terms and constants, the numbers apart. A **vector certificate**
(`CertV`) holds them all, a number of each replaced by the vector of its coordinates (`Vec`, read
as zero past its end), and `chkFnV` checks it in one walk of the body, `chkFn`'s with the
arithmetic done coordinate by coordinate. Coordinate `i` of a vector certificate is a certificate
(`CertV.proj`), and `chkFnV_proj` (`StaticVecSound.lean`) turns a vector check into the check of each.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-! ## Vectors -/

/-- Weights by coordinate, zero past the end. -/
abbrev Vec := List ℕ

def Vec.add : Vec → Vec → Vec
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: Vec.add as bs

def Vec.max : Vec → Vec → Vec
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => Max.max a b :: Vec.max as bs

def Vec.scale (n : ℕ) (a : Vec) : Vec := a.map (n * ·)

/-- Coordinate by coordinate at most. -/
def Vec.le : Vec → Vec → Bool
  | [], _ => true
  | a :: as, [] => Nat.beq a 0 && Vec.le as []
  | a :: as, b :: bs => Nat.ble a b && Vec.le as bs

/-- An affine bound by coordinate. -/
structure AffV where
  c : Vec
  cs : List (ℕ × Vec)
  deriving DecidableEq, Repr, Inhabited

/-- Coordinate `i`. -/
def AffV.proj (i : ℕ) (a : AffV) : Aff := ⟨a.c.getD i 0, a.cs.map fun q => (q.1, q.2.getD i 0)⟩

def AffV.add (a b : AffV) : AffV := ⟨a.c.add b.c, a.cs ++ b.cs⟩

def AffV.scale (n : ℕ) (a : AffV) : AffV := ⟨a.c.scale n, a.cs.map fun q => (q.1, q.2.scale n)⟩

def AffV.leB (a b : AffV) : Bool := a.c.le b.c && a.cs == b.cs

/-- A vector certificate: `Cert` with its bound by coordinate. -/
inductive CertV where
  | none
  | stat (pre : List (ℕ × ℕ)) (b : AffV) (ks : List (V × ℕ))
  | loop (endc : Option ℕ) (pre : List (ℕ × ℕ)) (b : AffV) (ks : List (V × ℕ))
  deriving Inhabited

/-- Coordinate `i`. -/
def CertV.proj (i : ℕ) : CertV → Cert
  | .none => .none
  | .stat pre b ks => .stat pre (b.proj i) ks
  | .loop endc pre b ks => .loop endc pre (b.proj i) ks

/-! ## The checker -/

abbrev AccV := AffV × List (ℕ × ℕ)

def AccV.proj (i : ℕ) (r : AccV) : Acc := (r.1.proj i, r.2)

def AccV.zero : AccV := (⟨[], []⟩, [])

def AccV.add (a b : AccV) : AccV := (a.1.add b.1, a.2 ++ b.2)

def AccV.join (a b : AccV) : AccV := (⟨a.1.c.max b.1.c, a.1.cs ++ b.1.cs⟩, a.2 ++ b.2)

def Option.addAccV : Option AccV → Option AccV → Option AccV
  | some a, some b => some (a.add b)
  | _, _ => none

def Option.maxAccV : Option AccV → Option AccV → Option AccV
  | some a, some b => some (a.join b)
  | _, _ => none

def maxBV {α : Type} (f : α → Option AccV) : List α → Option AccV
  | [] => some AccV.zero
  | a :: as => Option.maxAccV (f a) (maxBV f as)

def sumBV {α : Type} (f : α → Option AccV) : List α → Option AccV
  | [] => some AccV.zero
  | a :: as => Option.addAccV (f a) (sumBV f as)

/-- `termB` by coordinate. -/
def termBV (ρ : Env) (ps : List V) (args : List V) (q : ℕ × Vec) : Option AccV :=
  match args[q.1]? with
  | some v => match cls ρ ps v with
    | .pow e => some (⟨q.2.scale e, []⟩, [])
    | .param k => some (⟨[], [(k, q.2)]⟩, [])
    | .none => none
  | none => none

/-- `preB`, its bound zero. -/
def preBV (ρ : Env) (ps : List V) (args : List V) (q : ℕ × ℕ) : Option AccV :=
  match args[q.1]? with
  | some v => match cls ρ ps v with
    | .pow e => if preLt q.2 e = true ∧ e < 2 ^ 64 - 1 then some AccV.zero else none
    | .param k => some (⟨[], []⟩, [(k, q.2)])
    | .none => none
  | none => none

def transBV (ρ : Env) (ps : List V) (args : List V) (pre : List (ℕ × ℕ)) (b : AffV) : Option AccV :=
  Option.addAccV (some (⟨b.c, []⟩, []))
    (Option.addAccV (sumBV (termBV ρ ps args) b.cs) (sumBV (preBV ρ ps args) pre))

/-- `siteB` by coordinate, not counting words. -/
def siteBV (cert : FnId → CertV) (ρ : Env) (ps : List V) (g : FnId) (args : List V) :
    Option AccV :=
  match cert g with
  | .none => none
  | .stat pre b _ => transBV ρ ps args pre b
  | .loop endc pre b _ =>
      match args[0]? with
      | none => none
      | some v0 => match cls ρ ps v0 with
        | .pow a0 =>
            let endv : VCls := match endc with
              | some e => .pow e
              | none => match args[1]? with
                | some v1 => cls ρ ps v1
                | none => .none
            match endv with
            | .pow e =>
                if a0 < e ∧ e < 2 ^ 64 - 1 then
                  (transBV ρ ps args pre b).map fun r => ((r.1.scale (e - a0)).add ⟨[], []⟩, r.2)
                else none
            | .param k =>
                match transBV ρ ps args pre b with
                | some r => if r.1.cs = [] then some ((⟨[], [(k, r.1.c)]⟩ : AffV).add ⟨[], []⟩, (k, a0) :: r.2)
                  else none
                | none => none
            | .none => none
        | _ => none

/-- The constants after an atom, not counting words (`atomB false`). -/
def envAtom (ks : List (V × ℕ)) (ρ : Env × BEnv) : Atom → Env × BEnv
  | .const v w => match lookupK v ks with
      | some e => if constOk w e then ((v, e) :: ρ.1, ρ.2) else ρ
      | none => ρ
  | .copy d s => match lookupV s ρ.1 with
      | some e => ((d, e) :: ρ.1, ρ.2)
      | none => ρ
  | .add d x y => guardAtom ks ρ d x y
  | _ => ρ

/-- `siteBL` by coordinate, not counting words. -/
def siteBVL (cert : FnId → CertV) (ρ : Env) (ps : List V) (g : FnId) (args : List V) (a0 k : ℕ) :
    Option AccV :=
  match cert g, args[0]?, args[1]? with
  | .loop none pre b _, some v0, some v1 =>
      match cls ρ ps v0 with
      | .pow a => if a = a0 ∧ v1 = V.n k then
          match cls ρ ps v1 with
          | .pow e => if a0 ≤ e ∧ e < 2 ^ 64 - 1 then
              (transBV ρ ps args pre b).map fun r => ((r.1.scale (e - a0)).add ⟨[], []⟩, r.2)
            else none
          | .param k' => match transBV ρ ps args pre b with
            | some r => if r.1.cs = [] then some ((⟨[], [(k', r.1.c)]⟩ : AffV).add ⟨[], []⟩, (k', gT + a0) :: r.2)
              else none
            | none => none
          | .none => none
        else none
      | _ => none
  | _, _, _ => none

/-- `siteBC` by coordinate, not counting words. -/
def siteBVC (cert : FnId → CertV) (ρ : Env × BEnv) (ps : List V) (c : V) (g : FnId) (args : List V) :
    Option AccV :=
  match guardB ρ.2 c with
  | some (a0, k) => match siteBVL cert ρ.1 ps g args a0 k with
    | some r => some r
    | none => siteBV cert ρ.1 ps g args
  | none => siteBV cert ρ.1 ps g args

/-- `Vec.add` on the recursor. -/
noncomputable def vaddK (a : Vec) : Vec → Vec :=
  List.rec (motive := fun _ => Vec → Vec) (fun b => b)
    (fun x xs ih b => List.casesOn (motive := fun _ => Vec) b (x :: xs) fun y ys => Nat.add x y :: ih ys) a

/-- `Vec.max` on the recursor. -/
noncomputable def vmaxK (a : Vec) : Vec → Vec :=
  List.rec (motive := fun _ => Vec → Vec) (fun b => b)
    (fun x xs ih b => List.casesOn (motive := fun _ => Vec) b (x :: xs) fun y ys => maxK x y :: ih ys) a

theorem vaddK_eq : ∀ a b : Vec, vaddK a b = a.add b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => congrArg (Nat.add x y :: ·) (vaddK_eq a b)

theorem vmaxK_eq : ∀ a b : Vec, vmaxK a b = a.max b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
      show maxK x y :: vmaxK a b = _
      rw [maxK_eq, vmaxK_eq a b]; rfl

/-- `AccV.add`, for the kernel. -/
noncomputable def AccV.addK (a b : AccV) : AccV :=
  Prod.casesOn a fun a1 a2 => Prod.casesOn b fun b1 b2 => AffV.casesOn a1 fun c cs => AffV.casesOn b1 fun c' cs' =>
    (⟨vaddK c c', appR cs cs'⟩, appR a2 b2)

/-- `AccV.join`, for the kernel. -/
noncomputable def AccV.joinK (a b : AccV) : AccV :=
  Prod.casesOn a fun a1 a2 => Prod.casesOn b fun b1 b2 => AffV.casesOn a1 fun c cs => AffV.casesOn b1 fun c' cs' =>
    (⟨vmaxK c c', appR cs cs'⟩, appR a2 b2)

/-- `Option.addAccV`, for the kernel. -/
noncomputable def Option.addAccVK (x y : Option AccV) : Option AccV :=
  Option.rec none (fun a => Option.rec none (fun b => some (AccV.addK a b)) y) x

/-- `Option.maxAccV`, for the kernel. -/
noncomputable def Option.maxAccVK (x y : Option AccV) : Option AccV :=
  Option.rec none (fun a => Option.rec none (fun b => some (AccV.joinK a b)) y) x

theorem AccV.addK_eq' (a b : AccV) : AccV.addK a b = a.add b := by
  obtain ⟨⟨c, cs⟩, p⟩ := a; obtain ⟨⟨c', cs'⟩, p'⟩ := b
  simp [AccV.addK, AccV.add, AffV.add, appR_eq, vaddK_eq]

theorem AccV.addK_eq : AccV.addK = AccV.add := funext fun a => funext (AccV.addK_eq' a)

theorem Option.addAccVK_eq (x y : Option AccV) : Option.addAccVK x y = Option.addAccV x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [Option.addAccVK, Option.addAccV, AccV.addK_eq']

theorem Option.maxAccVK_eq (x y : Option AccV) : Option.maxAccVK x y = Option.maxAccV x y := by
  rcases x with _ | ⟨⟨c, cs⟩, p⟩ <;> rcases y with _ | ⟨⟨c', cs'⟩, p'⟩ <;>
    simp [Option.maxAccVK, Option.maxAccV, AccV.joinK, AccV.join, vmaxK_eq, appR_eq]

theorem consKV_eq (hs : Option (AccV × Option (Env × BEnv))) (hss : Env × BEnv → Option AccV) :
    consK AccV.addK hs hss = match hs with
      | none => none
      | some (r, some ρ') => Option.addAccV (some r) (hss ρ')
      | some (r, none) => some r := by
  rcases hs with _ | ⟨r, _ | ρ'⟩
  · rfl
  · rfl
  · show Option.rec none (fun b => some (AccV.addK r b)) (hss ρ') = Option.addAccV (some r) (hss ρ')
    cases hss ρ' <;> simp [Option.addAccV, AccV.addK_eq']

/-- **`stmtR` by coordinate**, not counting words. -/
noncomputable def stmtRV (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId) :
    Stmt → Env × BEnv → Option (AccV × Option (Env × BEnv)) :=
  @Stmt.rec (fun _ => Env × BEnv → Option (AccV × Option (Env × BEnv))) (fun _ => Env × BEnv → Option AccV)
    (fun _ => Env × BEnv → Option AccV)
    (fun a ρ => some (AccV.zero, some (envAtom ks ρ a)))
    (fun _ _ _ hz hn ρ => (Option.maxAccVK (hz ρ) (hn ρ)).map fun r => (r, some ρ))
    (fun _ _ ha ρ => (ha ρ).map fun r => (r, some ρ))
    (fun g args _ ρ => (siteBV cert ρ.1 ps g args).map fun r => (r, some ρ))
    (fun c g args ρ => if g = self then none
      else (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero)).map fun r => (r, some ρ))
    (fun _ gs args _ ρ => (maxBV (fun g => siteBV cert ρ.1 ps g args) gs).map fun r => (r, some ρ))
    (fun _ _ => some (AccV.zero, none))
    (fun _ => some AccV.zero)
    (fun _ _ hs hss ρ => consK AccV.addK (hs ρ) hss)
    (fun _ => some AccV.zero)
    (fun _ _ ha has ρ => Option.maxAccVK (ha ρ) (has ρ))

/-- `stmtRV` of a block. -/
noncomputable def blockRV (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId) :
    List Stmt → Env × BEnv → Option AccV :=
  @Stmt.rec_1 (fun _ => Env × BEnv → Option (AccV × Option (Env × BEnv))) (fun _ => Env × BEnv → Option AccV)
    (fun _ => Env × BEnv → Option AccV)
    (fun a ρ => some (AccV.zero, some (envAtom ks ρ a)))
    (fun _ _ _ hz hn ρ => (Option.maxAccVK (hz ρ) (hn ρ)).map fun r => (r, some ρ))
    (fun _ _ ha ρ => (ha ρ).map fun r => (r, some ρ))
    (fun g args _ ρ => (siteBV cert ρ.1 ps g args).map fun r => (r, some ρ))
    (fun c g args ρ => if g = self then none
      else (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero)).map fun r => (r, some ρ))
    (fun _ gs args _ ρ => (maxBV (fun g => siteBV cert ρ.1 ps g args) gs).map fun r => (r, some ρ))
    (fun _ _ => some (AccV.zero, none))
    (fun _ => some AccV.zero)
    (fun _ _ hs hss ρ => consK AccV.addK (hs ρ) hss)
    (fun _ => some AccV.zero)
    (fun _ _ ha has ρ => Option.maxAccVK (ha ρ) (has ρ))

/-- `stmtRV` of arms. -/
noncomputable def armsRV (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId) :
    List (List Stmt) → Env × BEnv → Option AccV :=
  @Stmt.rec_2 (fun _ => Env × BEnv → Option (AccV × Option (Env × BEnv))) (fun _ => Env × BEnv → Option AccV)
    (fun _ => Env × BEnv → Option AccV)
    (fun a ρ => some (AccV.zero, some (envAtom ks ρ a)))
    (fun _ _ _ hz hn ρ => (Option.maxAccVK (hz ρ) (hn ρ)).map fun r => (r, some ρ))
    (fun _ _ ha ρ => (ha ρ).map fun r => (r, some ρ))
    (fun g args _ ρ => (siteBV cert ρ.1 ps g args).map fun r => (r, some ρ))
    (fun c g args ρ => if g = self then none
      else (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero)).map fun r => (r, some ρ))
    (fun _ gs args _ ρ => (maxBV (fun g => siteBV cert ρ.1 ps g args) gs).map fun r => (r, some ρ))
    (fun _ _ => some (AccV.zero, none))
    (fun _ => some AccV.zero)
    (fun _ _ hs hss ρ => consK AccV.addK (hs ρ) hss)
    (fun _ => some AccV.zero)
    (fun _ _ ha has ρ => Option.maxAccVK (ha ρ) (has ρ))

/-- A `stat` vector certificate's check of a body of `fn`. -/
noncomputable def statBV (look : FnId → CertV) (pre : List (ℕ × ℕ)) (b : AffV) (ks : List (V × ℕ)) (w : Vec) (fn : Fn)
    (body : List Stmt) : Bool :=
  match blockRV look ks fn.params fn.id body ([], []) with
  | some r => AffV.leB ⟨w.add r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre)
  | none => false

/-- **The check of a function by coordinate** against its vector certificate `own`, its frame
weighing `w`, its callees' certificates by `look`. -/
noncomputable def chkFnV (look : FnId → CertV) (own : CertV) (w : Vec) (fn : Fn) : Bool :=
  match own with
  | .none => true
  | .stat pre b ks => statBV look pre b ks w fn fn.body || selSplit fn.body (statBV look pre b ks w fn)
  | .loop endc pre b ks =>
      match loopShape fn endc with
      | some pre' => match blockRV look ks fn.params fn.id pre' ([], []) with
        | some r => AffV.leB ⟨w.add r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre) &&
            b.cs.all (·.1 ≠ 0) && pre.all (·.1 ≠ 0)
        | none => false
      | none => false

end
end LeanVM.Guest.Memory
