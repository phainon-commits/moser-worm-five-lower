import Cloud.Route.Crop.Part0521Block0001
import Cloud.Route.Crop.Target0521
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0521Block0001
theorem linksP521L301S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L301S2O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L301S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0521Block0001
