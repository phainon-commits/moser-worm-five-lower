import Cloud.Route.Crop.Part0606Block0000
import Cloud.Route.Crop.Target0606
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0606Block0000
theorem linksP606L123S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P606L123S3O0.localLedger k = some b → Target0606.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P606L123S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP606L123S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P606L123S4O0.localLedger k = some b → Target0606.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P606L123S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP606L123S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P606L123S6O0.localLedger k = some b → Target0606.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P606L123S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0606Block0000
