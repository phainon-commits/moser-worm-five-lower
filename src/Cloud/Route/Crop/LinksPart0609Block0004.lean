import Cloud.Route.Crop.Part0609Block0004
import Cloud.Route.Crop.Target0609
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0609Block0004
theorem linksP609L1899S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP609L1899S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP609L1899S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S4O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP609L1900S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1900S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1900S0O0.localLedger at h
  simp at h
theorem linksP609L1900S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1900S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1900S1O0.localLedger at h
  simp at h
theorem linksP609L1900S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1900S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1900S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP609L1906S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP609L1906S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP609L1906S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S2O0.localLedger at h
  simp at h
theorem linksP609L1906S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP609L1906S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S4O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0609Block0004
