import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0225Block0007
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((225,1202,3,0),[(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137949377717646),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]),((225,1202,4,0),[(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]),((225,1202,5,0),[(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((225,1202,6,0),[(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]),((225,1256,1,0),[(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(20397725950284586,21757574346970226),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3373162974407244),(-5439393586742557,0),(-15065381665676732,-8610882487532389)]),((225,1256,3,0),[(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(20397725950284586,21757574346970226),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3703094521380585),(-5439393586742557,0),(-13469428455646493,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0225.rows batchQueries = true := by native_decide
theorem linksP225L1202S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1202S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1202S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP225L1202S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1202S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1202S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP225L1202S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1202S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1202S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP225L1202S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1202S6O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1202S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP225L1256S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1256S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1256S0O0.localLedger at h
  simp at h
theorem linksP225L1256S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1256S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1256S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP225L1256S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1256S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1256S2O0.localLedger at h
  simp at h
theorem linksP225L1256S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1256S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1256S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0007
