import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0012
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,2543,9,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((737,2543,10,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1716075381019286),(-5439393586742557,0),(-8610882487532389,0)]),((737,2543,11,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,-2045975943227191),(-10878787173485114,-5439393586742557),(-16150819792315179,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L2543S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L2543S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S10O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L2543S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S11O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0012
