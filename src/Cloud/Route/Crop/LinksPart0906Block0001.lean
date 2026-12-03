import Cloud.Route.Crop.Part0906Block0001
import Cloud.Route.Crop.Target0906
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0906Block0001
theorem linksP906L136S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S6O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP906L136S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S7O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP906L136S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S8O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0906Block0001
