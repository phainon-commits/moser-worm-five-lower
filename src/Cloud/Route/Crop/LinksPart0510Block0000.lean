import Cloud.Route.Crop.Part0510Block0000
import Cloud.Route.Crop.Target0510
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0510Block0000
theorem linksP510L59S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L59S0O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L59S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP510L59S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L59S1O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L59S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP510L131S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L131S1O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L131S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP510L131S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L131S2O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L131S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP510L131S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L131S3O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L131S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0510Block0000
