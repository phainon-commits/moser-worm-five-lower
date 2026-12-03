import Cloud.Route.Crop.Part0926Block0000
import Cloud.Route.Crop.Target0926
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0926Block0000
theorem linksP926L405S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S1O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S1O0.localLedger at h
  simp at h
theorem linksP926L405S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S2O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S2O0.localLedger at h
  simp at h
theorem linksP926L405S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S3O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S3O0.localLedger at h
  simp at h
theorem linksP926L405S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S4O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S4O0.localLedger at h
  simp at h
theorem linksP926L405S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S5O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S5O0.localLedger at h
  simp at h
theorem linksP926L405S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S6O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S6O0.localLedger at h
  simp at h
theorem linksP926L405S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S7O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S7O0.localLedger at h
  simp at h
theorem linksP926L405S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S8O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S8O0.localLedger at h
  simp at h
theorem linksP926L405S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S9O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S9O0.localLedger at h
  simp at h
theorem linksP926L405S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S10O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S10O0.localLedger at h
  simp at h
theorem linksP926L405S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S11O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S11O0.localLedger at h
  simp at h
theorem linksP926L445S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S0O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP926L445S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S1O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP926L445S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S2O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP926L445S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S3O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP926L449S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L449S0O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L449S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0926Block0000
