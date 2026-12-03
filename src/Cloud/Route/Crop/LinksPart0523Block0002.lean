import Cloud.Route.Crop.Part0523Block0002
import Cloud.Route.Crop.Target0523
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0523Block0002
theorem linksP523L365S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L365S2O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L365S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP523L367S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP523L367S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S4O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP523L367S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S5O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP523L367S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S8O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP523L367S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S9O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0523Block0002
