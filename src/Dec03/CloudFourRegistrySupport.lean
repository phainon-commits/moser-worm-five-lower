import Dec03.TerminalFourNative
open WormCoverage.TerminalCuts FifthStrict.TerminalFourNative
namespace FifthStrict.CloudFourRegistrySupport
theorem append {a b : List Cut} (ha : ∀ c ∈ a, StrictCut c) (hb : ∀ c ∈ b, StrictCut c) :
    ∀ c ∈ a ++ b, StrictCut c :=
  fun c h => (List.mem_append.mp h).elim (ha c) (hb c)
end FifthStrict.CloudFourRegistrySupport
