import Cloud.Route.Crop.Part0866Block0000
import Cloud.Route.Crop.Target0866
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0866Block0000
theorem linksP866L140S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L140S1O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L140S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP866L414S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L414S6O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L414S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP866L527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L527S0O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP866L538S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P866L538S4O0.localLedger k = some b → Target0866.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P866L538S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0866Block0000
