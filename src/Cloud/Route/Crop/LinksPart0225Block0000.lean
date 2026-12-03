import Cloud.Route.Crop.Part0225Block0000
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0000
theorem linksP225L35S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L35S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L35S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L35S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L35S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L35S1O0.localLedger at h
  simp at h
theorem linksP225L175S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L175S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L175S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L175S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L175S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L175S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L175S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L175S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L175S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L178S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S0O0.localLedger at h
  simp at h
theorem linksP225L178S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S1O0.localLedger at h
  simp at h
theorem linksP225L178S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S2O0.localLedger at h
  simp at h
theorem linksP225L178S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S3O0.localLedger at h
  simp at h
theorem linksP225L186S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L186S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L186S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L209S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L209S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L209S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L209S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L209S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L209S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L223S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L223S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L223S0O0.localLedger at h
  simp at h
theorem linksP225L223S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L223S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L223S1O0.localLedger at h
  simp at h
theorem linksP225L226S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L226S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L226S0O0.localLedger at h
  simp at h
theorem linksP225L226S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L226S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L226S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0000
