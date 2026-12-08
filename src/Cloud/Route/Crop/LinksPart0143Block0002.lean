import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0143Block0002
import Cloud.Route.Crop.Target0143
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0143Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((143,1844,7,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12107825276402045),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((143,1895,1,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(2567365238135247,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((143,1895,2,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(2799992371847592,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((143,1895,4,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(2543707288860715,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,16741822487671397),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((143,1895,6,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(1597434714163659,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((143,1895,8,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((143,1895,10,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((143,1895,12,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((143,1896,1,0),[(4716158501352293,7074237752028440),(84890853024341283,91965090776369723),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0143.rows batchQueries = true := by native_decide
theorem linksP143L1844S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1844S7O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1844S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP143L1895S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S0O0.localLedger at h
  simp at h
theorem linksP143L1895S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP143L1895S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S2O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP143L1895S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S4O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP143L1895S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S6O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP143L1895S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S8O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP143L1895S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S10O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP143L1895S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1895S12O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1895S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP143L1896S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1896S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1896S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP143L2357S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L2357S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L2357S0O0.localLedger at h
  simp at h
theorem linksP143L2357S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L2357S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L2357S1O0.localLedger at h
  simp at h
theorem linksP143L2357S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L2357S2O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L2357S2O0.localLedger at h
  simp at h
theorem linksP143L2357S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L2357S3O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L2357S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0143Block0002
