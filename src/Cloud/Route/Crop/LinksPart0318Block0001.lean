import Cloud.Route.Crop.Part0318Block0001
import Cloud.Route.Crop.Target0318
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0318Block0001
theorem linksP318L839S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L839S5O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L839S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP318L839S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L839S6O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L839S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0318Block0001
