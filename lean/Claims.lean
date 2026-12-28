import Model

/-! Author dIHlHIb. AI-made, no human review.
Costs are in physical LUT sites, with both ports available at each site. -/
namespace Products.Sites

def TileOptimum (a b c : BitVec 4) (d : Nat) : Prop :=
  MinimumThree a b c d ∧
  ∀ ss p, Computes a b c ss p → ss.length = 3 → d ≤ levels ss p

/-- The same seven input pins serve all shapes. The unused high input is
independent and the equation must hold for both values of that input. -/
abbrev Word := BitVec 4 → BitVec 3 → BitVec 8

def extend {n : Nat} (signed : Bool) (x : BitVec n) : BitVec 6 :=
  if signed then x.signExtend 6 else x.zeroExtend 6

def product33 (sx sy : Bool) : Word := fun x y =>
  (extend sx (x.extractLsb' 0 3) * extend sy y).zeroExtend 8

def product42 (sx sy : Bool) : Word := fun x y =>
  (extend sx x * extend sy (y.extractLsb' 0 2)).zeroExtend 8

def Realizes (f : Word) (ss : List Site) (p : Ports) : Prop :=
  ∀ x y, let bit := fun i => pin (pool ss) i x y
         pack (bit p.p0) (bit p.p1) (bit p.p2) (bit p.p3) (bit p.p4) (bit p.p5) = f x y

def ProductOptimum (f : Word) (direct : Nat) : Prop :=
  (∃ ss p, Realizes f ss p ∧ ss.length = 4 ∧ levels ss p = 2) ∧
  (∀ ss p, Realizes f ss p → 4 ≤ ss.length) ∧
  (∃ ss p, Realizes f ss p ∧ ss.length = direct ∧ levels ss p = 1) ∧
  (∀ ss p, Realizes f ss p → levels ss p ≤ 1 → direct ≤ ss.length)

def FullProducts : Prop :=
  ∀ sx sy, ProductOptimum (product33 sx sy) 5 ∧
    ProductOptimum (product42 sx sy) (if sx && !sy then 4 else 5)

/-- In tiles.tsv order. Bit zero of each mask selects x₀. -/
def SelectedTiles : Prop :=
  TileOptimum 0b1101 0b1101 0b0001 2 ∧  -- 11867
  TileOptimum 0b1111 0b1100 0b0001 2 ∧  -- 11872
  TileOptimum 0b0111 0b1101 0b0100 2 ∧  -- 15576
  TileOptimum 0b0011 0b1111 0b0100 2 ∧  -- 15610
  TileOptimum 0b0011 0b1101 0b0101 3 ∧  -- 15624
  TileOptimum 0b0111 0b1010 0b0110 2 ∧  -- 16790
  TileOptimum 0b0111 0b1110 0b0100 2 ∧  -- 16795
  TileOptimum 0b0101 0b1101 0b0101 2 ∧  -- 16798
  TileOptimum 0b0101 0b1111 0b0100 2 ∧  -- 16803
  TileOptimum 0b0111 0b1100 0b0101 2 ∧  -- 16809
  TileOptimum 0b1111 0b1010 0b0100 2 ∧  -- 16810
  TileOptimum 0b0001 0b1111 0b0101 2 ∧  -- 16831
  TileOptimum 0b0011 0b1110 0b0101 2 ∧  -- 16843
  TileOptimum 0b1111 0b1000 0b0110 2 ∧  -- 19139
  TileOptimum 0b1011 0b1000 0b0111 2 ∧  -- 19177
  TileOptimum 0b1011 0b1010 0b0110 2 ∧  -- 19186
  TileOptimum 0b0111 0b0101 0b1010 2 ∧  -- 20297
  TileOptimum 0b1111 0b0101 0b1000 2 ∧  -- 20325
  TileOptimum 0b0011 0b0111 0b1010 2 ∧  -- 20342
  TileOptimum 0b1011 0b0001 0b1011 2 ∧  -- 20343
  TileOptimum 0b1011 0b0011 0b1010 2 ∧  -- 20350
  TileOptimum 0b0011 0b0101 0b1011 2 ∧  -- 20351
  TileOptimum 0b0101 0b0101 0b1011 2 ∧  -- 21216
  TileOptimum 0b0111 0b0100 0b1011 2 ∧  -- 21225
  TileOptimum 0b1101 0b0101 0b1001 2 ∧  -- 21240
  TileOptimum 0b1111 0b0100 0b1001 2 ∧  -- 21247
  TileOptimum 0b1001 0b0011 0b1011 2 ∧  -- 21271
  TileOptimum 0b0111 0b1111 0b0100 2 ∧  -- 21860
  TileOptimum 0b1011 0b0011 0b1011 2  -- 24389

def Core : Prop := SelectedTiles ∧ FullProducts
end Products.Sites
