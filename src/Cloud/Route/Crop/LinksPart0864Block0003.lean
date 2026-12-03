import Cloud.Route.Crop.Part0864Block0003
import Cloud.Route.Crop.Target0864
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0864Block0003
theorem linksP864L3986S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3986S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3986S0O0.localLedger at h
  simp at h
theorem linksP864L3987S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3987S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3987S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP864L4321S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP864L4321S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP864L4321S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S2O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP864L4321S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L4321S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L4321S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0864Block0003
