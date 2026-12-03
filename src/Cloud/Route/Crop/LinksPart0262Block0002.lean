import Cloud.Route.Crop.Part0262Block0002
import Cloud.Route.Crop.Target0262
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0262Block0002
theorem linksP262L142S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L142S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L142S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L143S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L143S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L143S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L143S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L143S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L143S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L144S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L144S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L144S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L144S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L144S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L144S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L144S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L144S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L144S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L158S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L158S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L158S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S6O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP262L158S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L158S7O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L158S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0262Block0002
