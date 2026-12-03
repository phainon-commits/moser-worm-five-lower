import Cloud.Route.Crop.Part0595Block0000
import Cloud.Route.Crop.Target0595
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0595Block0000
theorem linksP595L94S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L94S3O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L94S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP595L137S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L137S0O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L137S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP595L152S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L152S2O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L152S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP595L152S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L152S3O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L152S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0595Block0000
