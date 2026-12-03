import Cloud.Route.Crop.Part0241Block0002
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0002
theorem linksP241L178S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L178S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L178S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP241L178S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L178S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L178S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP241L182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP241L182S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S1O0.localLedger at h
  simp at h
theorem linksP241L182S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S2O0.localLedger at h
  simp at h
theorem linksP241L182S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S3O0.localLedger at h
  simp at h
theorem linksP241L182S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP241L182S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S5O0.localLedger at h
  simp at h
theorem linksP241L182S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S8O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S8O0.localLedger at h
  simp at h
theorem linksP241L182S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S9O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S9O0.localLedger at h
  simp at h
theorem linksP241L185S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L185S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L185S0O0.localLedger at h
  simp at h
theorem linksP241L185S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L185S7O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L185S7O0.localLedger at h
  simp at h
theorem linksP241L194S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L194S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L194S5O0.localLedger at h
  simp at h
theorem linksP241L194S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L194S9O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L194S9O0.localLedger at h
  simp at h
theorem linksP241L194S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L194S10O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L194S10O0.localLedger at h
  simp at h
theorem linksP241L229S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L229S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L229S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0002
