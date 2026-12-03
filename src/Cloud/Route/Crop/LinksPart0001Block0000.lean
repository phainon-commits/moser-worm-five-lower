import Cloud.Route.Crop.Part0001Block0000
import Cloud.Route.Crop.Target0001
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0001Block0000
theorem linksP1L1621S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1621S0O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1621S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP1L1629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1629S0O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP1L1816S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1816S1O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1816S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP1L1836S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1836S0O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1836S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0001Block0000
