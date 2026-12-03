import Cloud.Route.Crop.Part0519Block0000
import Cloud.Route.Crop.Target0519
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0519Block0000
theorem linksP519L37S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S0O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP519L37S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S1O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP519L37S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S2O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP519L37S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S3O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0519Block0000
