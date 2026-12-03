import Cloud.Route.Crop.Part0139Block0000
import Cloud.Route.Crop.Target0139
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0139Block0000
theorem linksP139L353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S0O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP139L353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S1O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP139L353S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S2O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S2O0.localLedger at h
  simp at h
theorem linksP139L353S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S3O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP139L353S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S4O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP139L353S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S5O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP139L353S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S6O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP139L353S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S7O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP139L353S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S8O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S8O0.localLedger at h
  simp at h
theorem linksP139L353S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S9O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S9O0.localLedger at h
  simp at h
theorem linksP139L353S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S10O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S10O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0139Block0000
