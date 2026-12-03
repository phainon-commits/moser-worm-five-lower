import Cloud.Route.Crop.Part0590Block0001
import Cloud.Route.Crop.Target0590
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0590Block0001
theorem linksP590L112S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L112S3O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L112S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP590L122S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L122S3O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L122S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP590L150S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L150S0O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L150S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0590Block0001
