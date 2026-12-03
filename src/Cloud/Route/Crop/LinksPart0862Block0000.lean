import Cloud.Route.Crop.Part0862Block0000
import Cloud.Route.Crop.Target0862
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0862Block0000
theorem linksP862L205S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L205S0O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L205S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP862L298S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L298S0O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L298S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP862L324S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L324S0O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L324S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP862L408S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L408S4O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L408S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP862L413S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L413S4O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L413S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0862Block0000
