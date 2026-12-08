import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0225Block0006
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((225,1194,1,0),[(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((225,1194,2,0),[(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]),((225,1194,3,0),[(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1734391700847787),(-5439393586742557,0),(-8610882487532389,0)]),((225,1194,4,0),[(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87766149538196),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((225,1194,5,0),[(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]),((225,1202,2,0),[(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1734189219008540),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0225.rows batchQueries = true := by native_decide
theorem linksP225L1031S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S8O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S8O0.localLedger at h
  simp at h
theorem linksP225L1031S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S9O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S9O0.localLedger at h
  simp at h
theorem linksP225L1031S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S11O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S11O0.localLedger at h
  simp at h
theorem linksP225L1031S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S12O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S12O0.localLedger at h
  simp at h
theorem linksP225L1031S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S13O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S13O0.localLedger at h
  simp at h
theorem linksP225L1194S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S0O0.localLedger at h
  simp at h
theorem linksP225L1194S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP225L1194S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP225L1194S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP225L1194S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP225L1194S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP225L1194S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S6O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S6O0.localLedger at h
  simp at h
theorem linksP225L1194S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1194S7O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1194S7O0.localLedger at h
  simp at h
theorem linksP225L1202S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1202S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1202S0O0.localLedger at h
  simp at h
theorem linksP225L1202S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1202S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1202S1O0.localLedger at h
  simp at h
theorem linksP225L1202S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1202S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1202S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0006
