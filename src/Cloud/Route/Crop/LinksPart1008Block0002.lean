import Cloud.Route.Crop.Part1008Block0002
import Cloud.Route.Crop.Target1008
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart1008Block0002
theorem linksP1008L3052S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3052S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3052S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP1008L3053S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3053S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3053S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP1008L3391S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3391S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3391S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP1008L3391S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3391S1O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3391S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart1008Block0002
