import Trace

/-! Author dIHlHIb. AI-made, no human review.
Demand bits are charged once, at their first usable occurrence. -/
namespace Products.Sites
def bits : List Nat := [0,1,2,3,4,5]
def col (f : Word) (i : Nat) : Wire := fun x y => (f x y).extractLsb' i 1
def sep (f : Word) (rs : List Row) : Bool :=
  bits.all fun i =>
    inputs.all (fun w => signature rs (col f i) != signature rs w) &&
    bits.all (fun j => i == j || signature rs (col f i) != signature rs (col f j))

def Covers (f : Word) (d : Nat) (R : List Timed) (todo : List Nat) : Prop :=
  ∀ i ∈ todo, ∃ t ≤ d, (col f i,t) ∈ R

def Unique (f : Word) : Prop :=
  ∀ i ∈ bits, ∀ j ∈ bits, col f i = col f j → i = j

theorem demand {f ss p rs d} (ok : Realizes f ss p) (s : sep f rs = true)
    (depth : levels ss p ≤ d) :
    Unique f ∧ ∃ R, Run start ss.length R ∧ Covers f d R bits := by
  obtain ⟨R,h,r⟩ := execute ss
  constructor
  · intro i hi j hj e
    have b := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp s i hi)).2 j hj
    simpa [e] using b
  refine ⟨R,r,?_⟩
  have each (i k : Nat) (hi : i ∈ bits) (hk : (depths ss).getD k 0 ≤ d)
      (e : col f i = pin (pool ss) k) : ∃ t ≤ d, (col f i,t) ∈ R := by
    have m := timedPin ss k
    rw [h,← e] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨w,m,eq⟩ := List.mem_map.mp m
      have ne := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp s i hi)).1 w m
      have hw : w = col f i := congrArg Prod.fst eq
      simp [hw] at ne
    · exact ⟨_,hk,m⟩
  have eq (x y) := unpack (pin (pool ss) p.p0 x y)
    (pin (pool ss) p.p1 x y) (pin (pool ss) p.p2 x y) (pin (pool ss) p.p3 x y)
    (pin (pool ss) p.p4 x y) (pin (pool ss) p.p5 x y)
  simp only [levels,List.foldl_cons,List.foldl_nil,Nat.max_le] at depth
  intro i hi
  have m := hi
  simp only [bits,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · apply each 0 p.p0 hi (by omega)
    funext x y; unfold col; rw [← ok x y]; exact (eq x y).1
  · apply each 1 p.p1 hi (by omega)
    funext x y; unfold col; rw [← ok x y]; exact (eq x y).2.1
  · apply each 2 p.p2 hi (by omega)
    funext x y; unfold col; rw [← ok x y]; exact (eq x y).2.2.1
  · apply each 3 p.p3 hi (by omega)
    funext x y; unfold col; rw [← ok x y]; exact (eq x y).2.2.2.1
  · apply each 4 p.p4 hi (by omega)
    funext x y; unfold col; rw [← ok x y]; exact (eq x y).2.2.2.2.1
  · apply each 5 p.p5 hi (by omega)
    funext x y; unfold col; rw [← ok x y]; exact (eq x y).2.2.2.2.2

inductive Charge (f : Word) (d : Nat) (u : Timed) (xs : List Nat) : List Nat → Prop
  | skip : Charge f d u xs xs
  | use (i : Nat) : i ∈ xs → u.1 = col f i → u.2 ≤ d → Charge f d u xs (xs.erase i)

theorem peel {f d u R xs} (uniq : Unique f) (sub : xs ⊆ bits) (nd : xs.Nodup)
    (h : Covers f d (u::R) xs) :
    ∃ ys, Charge f d u xs ys ∧ Covers f d R ys ∧ ys ⊆ xs ∧ ys.Nodup := by
  by_cases e : ∃ i ∈ xs, u.1 = col f i ∧ u.2 ≤ d
  · obtain ⟨i,m,eq,t⟩ := e
    refine ⟨_,.use i m eq t,?_,List.erase_sublist.subset,nd.erase i⟩
    intro j hj
    have mj := List.mem_of_mem_erase hj
    obtain ⟨a,b,c⟩ := h j mj
    refine ⟨a,b,?_⟩
    rcases List.mem_cons.mp c with e|e
    · have ij := uniq j (sub mj) i (sub m) ((congrArg Prod.fst e).trans eq)
      subst j; exact False.elim (nd.not_mem_erase hj)
    · exact e
  · refine ⟨_,.skip,?_,List.Subset.refl _,nd⟩
    intro i m
    obtain ⟨a,b,c⟩ := h i m
    refine ⟨a,b,?_⟩
    rcases List.mem_cons.mp c with he|he
    · subst u; exact False.elim (e ⟨i,m,rfl,b⟩)
    · exact he

theorem basic {P d} (h : early P d ⊆ inputs) {u v : Timed}
    (x : d ≤ u.2) (y : d ≤ v.2) : early (P ++ [u,v]) d ⊆ inputs := by
  intro w m
  obtain ⟨n,lt,m⟩ := mem_early.mp m
  rcases List.mem_append.mp m with m|m
  · exact h (mem_early.mpr ⟨n,lt,m⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp_all <;> omega

theorem first (d) : early start d ⊆ inputs := by
  intro w m
  obtain ⟨n,_,m⟩ := mem_early.mp m
  obtain ⟨x,h,e⟩ := List.mem_map.mp m
  have ex : x = w := congrArg Prod.fst e
  exact ex ▸ h

def cost (wt : Nat → Nat) (xs : List Nat) := (xs.map wt).sum

theorem eraseCost {i xs} (wt) (h : i ∈ xs) : cost wt xs = wt i + cost wt (xs.erase i) := by
  induction xs with
  | nil => contradiction
  | cons j js ih =>
    by_cases e : j = i
    · subst j; simp [cost]
    · have ht := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simp only [cost,List.erase_cons,List.map_cons,List.sum_cons,beq_eq_false_iff_ne.mpr e,
        Bool.false_eq_true,↓reduceIte]
      unfold cost at ih
      rw [ih ht]; omega

theorem weighted {f d P n R xs} (uniq : Unique f) (sub : xs ⊆ bits) (nd : xs.Nodup)
    (r : Run P n R) (h : Covers f d R xs) (bound : d ≤ 1) (base : early P 1 ⊆ inputs)
    (wt : Nat → Nat) (small : ∀ i ∈ bits, wt i ≤ 2)
    (pair : ∀ i ∈ bits, ∀ j ∈ bits, i ≠ j → Fits inputs (col f i) (col f j) →
      wt i + wt j ≤ 2) : cost wt xs ≤ 2*n := by
  induction r generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons i is => obtain ⟨_,_,m⟩ := h i List.mem_cons_self; contradiction
  | @step P u v n R g _ ih =>
    obtain ⟨ys,a,h,t,ny⟩ := peel uniq sub nd h
    obtain ⟨zs,b,h,k,nz⟩ := peel uniq (fun _ h => sub (t h)) ny h
    have le := ih (fun _ h => sub (t (k h))) nz h (basic base g.1 (Nat.le_trans g.1 g.2.1))
    cases a with
    | skip =>
      cases b with
      | skip => omega
      | use j m _ _ => rw [eraseCost wt m]; have := small j (sub m); omega
    | use i m eq _ =>
      rw [eraseCost wt m]
      cases b with
      | skip => have := small i (sub m); omega
      | use j mj ej tj =>
        rw [eraseCost wt mj]
        have fit := (g.2.2.2 1 (Nat.le_trans tj bound)).mono (fun _ e => base e)
        rw [eq,ej] at fit
        have ne : i ≠ j := by intro e; subst j; exact nd.not_mem_erase mj
        have := pair i (sub m) j (sub (List.mem_of_mem_erase mj)) ne fit
        omega
end Products.Sites
