import Cloud.Geometry.OpenCuts
import Dec03.FrozenRegistryGap
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry
def Good (bs : List Block) : Prop := ∀ b ∈ bs, Sound b.catalog.toList
theorem no_blocks : Good [] := by simp [Good]
theorem add_block {b : Block} {bs : List Block} (good : Sound b.catalog.toList) (tail : Good bs) : Good (b::bs) := by
  intro t ht
  rcases List.mem_cons.mp ht with eq | mem
  · subst t; exact good
  · exact tail t mem
theorem join_blocks {a b : List Block} (ha : Good a) (hb : Good b) : Good (a++b) :=
  fun c h => (List.mem_append.mp h).elim (ha c) (hb c)

theorem remaining_of_good (good : Good blocks.toList) : TerminalCutArea.Registry.RemainingGeometry := by
  apply TerminalCutArea.Registry.remaining_of_cut_bound
  intro bi blk i c hb hc _
  exact good blk (by simpa using Array.mem_of_getElem? hb) c (by simpa using Array.mem_of_getElem? hc)
end FifthStrict.CloudGeometry
