import Proof_tile_11867
import Proof_tile_11872
import Proof_tile_15576
import Proof_tile_15610
import Proof_tile_15624
import Proof_tile_16790
import Proof_tile_16795
import Proof_tile_16798
import Proof_tile_16803
import Proof_tile_16809
import Proof_tile_16810
import Proof_tile_16831
import Proof_tile_16843
import Proof_tile_19139
import Proof_tile_19177
import Proof_tile_19186
import Proof_tile_20297
import Proof_tile_20325
import Proof_tile_20342
import Proof_tile_20343
import Proof_tile_20350
import Proof_tile_20351
import Proof_tile_21216
import Proof_tile_21225
import Proof_tile_21240
import Proof_tile_21247
import Proof_tile_21271
import Proof_tile_21860
import Proof_tile_24389
import Proof_mul33_uu
import Proof_mul33_su
import Proof_mul33_us
import Proof_mul33_ss
import Proof_mul42_uu
import Proof_mul42_su
import Proof_mul42_us
import Proof_mul42_ss

/-! Author dIHlHIb. AI-made, no human review. -/
namespace Products.Sites
theorem selected_optima : SelectedTiles := by
  exact ⟨tile_11867.optimum,
    tile_11872.optimum,
    tile_15576.optimum,
    tile_15610.optimum,
    tile_15624.optimum,
    tile_16790.optimum,
    tile_16795.optimum,
    tile_16798.optimum,
    tile_16803.optimum,
    tile_16809.optimum,
    tile_16810.optimum,
    tile_16831.optimum,
    tile_16843.optimum,
    tile_19139.optimum,
    tile_19177.optimum,
    tile_19186.optimum,
    tile_20297.optimum,
    tile_20325.optimum,
    tile_20342.optimum,
    tile_20343.optimum,
    tile_20350.optimum,
    tile_20351.optimum,
    tile_21216.optimum,
    tile_21225.optimum,
    tile_21240.optimum,
    tile_21247.optimum,
    tile_21271.optimum,
    tile_21860.optimum,
    tile_24389.optimum⟩

theorem full_optima : FullProducts := by
  intro sx sy
  cases sx <;> cases sy
  · exact ⟨mul33_uu.optimum,mul42_uu.optimum⟩
  · exact ⟨mul33_us.optimum,mul42_us.optimum⟩
  · exact ⟨mul33_su.optimum,mul42_su.optimum⟩
  · exact ⟨mul33_ss.optimum,mul42_ss.optimum⟩

theorem core_optima : Core := ⟨selected_optima,full_optima⟩
#print axioms core_optima
end Products.Sites
