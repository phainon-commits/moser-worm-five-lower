import Cloud.Route.Crop.Part0368Block0000
import Cloud.Route.Crop.Target0368
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0368Block0000
theorem linksP368L330S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P368L330S0O0.localLedger k = some b → Target0368.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P368L330S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP368L330S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P368L330S1O0.localLedger k = some b → Target0368.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P368L330S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0368Block0000
