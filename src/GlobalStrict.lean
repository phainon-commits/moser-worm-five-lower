import Dec03.SemanticRoute
import Cloud.EndToEnd

open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Later
namespace FifthStrict.GlobalStrict
open SemanticRoute TerminalCutArea.Registry

theorem fifth_worm_monotone : mu4 ≤ mu5 := mu4_le_mu5

theorem fifth_worm_strict_of_route (start : Ledger)
    (roots : ∀ (g j : Nat) (row : Row) (b : Box), Partition.partGroups[g]? = some row →
      row.cuts[j]? = some b → ¬Known b → Enters start b)
    (chain : Carries start frozen) (geom : RemainingGeometry) :
    mu4 < mu5 := by
  have gap := global_gap start roots chain geom
  have positive : (0 : ℝ) < U4 - Tight.tight := by
    norm_num [U4, U4Q, Tight.tight, Tight.tightQ]
  linarith
theorem fifth_worm_strict : mu4 < mu5 := by
  have gap := CloudEndToEnd.gap
  have positive : (0 : ℝ) < U4 - Tight.tight := by
    norm_num [U4, U4Q, Tight.tight, Tight.tightQ]
  linarith

end FifthStrict.GlobalStrict
