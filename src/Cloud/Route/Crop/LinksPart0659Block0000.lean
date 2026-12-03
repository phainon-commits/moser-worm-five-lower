import Cloud.Route.Crop.Part0659Block0000
import Cloud.Route.Crop.Target0659
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0659Block0000
theorem linksP659L632S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L632S0O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L632S0O0.localLedger at h
  simp at h
theorem linksP659L662S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L662S0O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L662S0O0.localLedger at h
  simp at h
theorem linksP659L937S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L937S1O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L937S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP659L937S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L937S2O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L937S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP659L937S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L937S3O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L937S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP659L939S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L939S0O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L939S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP659L939S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L939S1O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L939S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP659L976S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L976S4O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L976S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP659L976S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L976S5O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L976S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0659Block0000
