import Demands

/-! Author dIHlHIb. AI-made, no human review.
Two lower bounds. With one layer, charge each site at most two units.
With no spare ports, both ports must pay for new demand bits. -/
namespace Products.Sites

def directCheck (f : Word) (wt : Nat → Nat) (c : Nat → Nat → Cut) : Bool :=
  bits.all fun i => wt i ≤ 2 && bits.all fun j =>
    i == j || wt i + wt j ≤ 2 || reject inputs (col f i) (col f j) (c i j)

theorem oneLayer {f wt c rs k} (s : sep f rs = true)
    (checked : directCheck f wt c = true) (price : 2*k ≤ cost wt bits + 1) :
    ∀ ss p, Realizes f ss p → levels ss p ≤ 1 → k ≤ ss.length := by
  intro ss p ok dep
  obtain ⟨uniq,R,r,h⟩ := demand ok s dep
  have a := List.all_eq_true.mp checked
  have w := weighted uniq (List.Subset.refl _) (by decide) r h (Nat.le_refl _) (first _) wt
    (fun i m => of_decide_eq_true (Bool.and_eq_true_iff.mp (a i m)).1) (by
      intro i mi j mj ne fit
      have b := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (a i mi)).2 j mj
      have no : ¬ reject inputs (col f i) (col f j) (c i j) = true := fun e => reject_sound e fit
      simpa [ne,no] using b)
  omega

def more (f : Word) (allow : List Nat) (i : Nat) : List Wire :=
  if i ∈ allow then [col f i] else []

/-- A missing cut asks us to continue with that pair. The allow list
can omit a bit only if that bit cannot be used by a later site under
the depth limit. The second test for O5 accounts for a deeper I5. -/
structure Book where
  allow : List Nat
  cut : List Nat → Nat → Nat → Option Cut
  shallow : Nat → Nat → Cut

def guardPair (f : Word) (b : Book) (i j : Nat) :=
  (i ∈ b.allow || reject inputs (col f i) (col f i) (b.shallow i i)) &&
  (j ∈ b.allow || reject inputs (col f i) (col f j) (b.shallow i j))

def audit (f : Word) (b : Book) : Nat → List Wire → List Nat → Bool
  | 0, _, _ => false
  | n+1, A, xs => xs.all fun i => (xs.erase i).all fun j =>
    match b.cut xs i j with
    | some c => reject A (col f i) (col f j) c
    | none => guardPair f b i j &&
      audit f b n (A ++ more f b.allow i ++ more f b.allow j) ((xs.erase i).erase j)

theorem capacity {f d P n R xs} (uniq : Unique f) (sub : xs ⊆ bits) (nd : xs.Nodup)
    (r : Run P n R) (h : Covers f d R xs) : xs.length ≤ 2*n := by
  induction r generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons i is => obtain ⟨_,_,m⟩ := h i List.mem_cons_self; contradiction
  | step _ _ ih =>
    obtain ⟨ys,a,h,t,ny⟩ := peel uniq sub nd h
    obtain ⟨zs,b,h,k,nz⟩ := peel uniq (fun _ h => sub (t h)) ny h
    have le := ih (fun _ h => sub (t (k h))) nz h
    have single {u xs ys} (x : Charge f d u xs ys) : xs.length ≤ ys.length+1 := by
      cases x with
      | skip => omega
      | use _ m _ _ => rw [List.length_erase_of_mem m]; omega
    have := single a
    have := single b
    omega

theorem audit_sound {f b n A xs P R d} (uniq : Unique f) (sub : xs ⊆ bits) (nd : xs.Nodup)
    (r : Run P n R) (h : Covers f d R xs) (tight : 2*n ≤ xs.length)
    (base : early P 1 ⊆ inputs) (avail : early P d ⊆ A)
    (lim : d ≤ 2 ∨ bits ⊆ b.allow) (checked : audit f b n A xs = true) : False := by
  induction r generalizing xs A with
  | nil => contradiction
  | @step P u v n R g r ih =>
    obtain ⟨ys,a,h,t,ny⟩ := peel uniq sub nd h
    have cy := List.Subset.trans t sub
    obtain ⟨zs,c,h,k,nz⟩ := peel uniq cy ny h
    have cz := List.Subset.trans k cy
    have size := capacity uniq cz nz r h
    have drop {u xs ys} (x : Charge f d u xs ys) : xs.length ≤ ys.length+1 := by
      cases x with
      | skip => omega
      | use _ m _ _ => rw [List.length_erase_of_mem m]; omega
    have da := drop a
    have dc := drop c
    cases a with
    | skip => omega
    | use i m eu _ =>
      cases c with
      | skip => omega
      | use j mj ev tv =>
        rw [audit] at checked
        have test := List.all_eq_true.mp (List.all_eq_true.mp checked i m) j mj
        have fit := (g.2.2.2 d tv).mono (fun _ e => avail e)
        rw [eu,ev] at fit
        split at test
        next => exact reject_sound test fit
        next =>
          obtain ⟨guard,tail⟩ := Bool.and_eq_true_iff.mp test
          obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp guard
          apply ih cz nz h (by omega) (basic base g.1 (Nat.le_trans g.1 g.2.1)) _ tail
          intro w mem
          obtain ⟨t,lt,mw⟩ := mem_early.mp mem
          rcases List.mem_append.mp mw with old|fresh
          · exact List.mem_append_left _ (List.mem_append_left _ (avail (mem_early.mpr ⟨_,lt,old⟩)))
          simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
          rcases fresh with rfl|rfl
          · have ok : i ∈ b.allow := by
              rcases lim with lim|lim
              · rcases Bool.or_eq_true_iff.mp lo with yes|bad
                · exact of_decide_eq_true yes
                · have p := (g.2.2.1 1 (by simp; omega)).mono (fun _ e => base e)
                  rw [eu] at p
                  exact False.elim (reject_sound bad p)
              · exact lim (sub m)
            exact List.mem_append_left _ (List.mem_append_right _ (by simp [more,ok,← eu]))
          · have ok : j ∈ b.allow := by
              rcases lim with lim|lim
              · rcases Bool.or_eq_true_iff.mp hi with yes|bad
                · exact of_decide_eq_true yes
                · have p := (g.2.2.2 1 (by simp; omega)).mono (fun _ e => base e)
                  rw [eu,ev] at p
                  exact False.elim (reject_sound bad p)
              · exact lim (cy mj)
            exact List.mem_append_right _ (by simp [more,ok,← ev])

theorem exclusion {f b rs d ss p} (s : sep f rs = true)
    (checked : audit f b 3 inputs bits = true)
    (lim : d ≤ 2 ∨ bits ⊆ b.allow) (ok : Realizes f ss p) (depth : levels ss p ≤ d) :
    4 ≤ ss.length := by
  obtain ⟨uniq,R,r,h⟩ := demand ok s depth
  have cap := capacity uniq (List.Subset.refl _) (by decide) r h
  change 6 ≤ _ at cap
  by_cases eq : ss.length = 3
  · rw [eq] at r
    exact False.elim (audit_sound uniq (List.Subset.refl _) (by decide) r h
      (by decide) (first _) (first _) lim checked)
  · omega

end Products.Sites
