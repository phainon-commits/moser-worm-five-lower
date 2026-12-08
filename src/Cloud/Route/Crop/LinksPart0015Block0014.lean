import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0014
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,6198,0,0),[(0,4716158501352293),(91965090776369723,99039328528398163),(0,3537118876014220),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,16065037388340847),(-2719696793371279,0),(6458161865649291,6996342021120065)]),((15,6198,1,0),[(0,4716158501352293),(91965090776369723,99039328528398163),(0,3537118876014220),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15793963925329566),(-2719696793371279,0),(6458161865649291,6996342021120065)]),((15,6198,3,0),[(0,4716158501352293),(99039328528398163,106113566280426603),(0,3537118876014220),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,16532536249819818),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((15,6281,0,0),[(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8610882487532388,12342001648386205),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291)]),((15,6281,2,0),[(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,16851196547933746),(-1359848396685640,0),(4305441243766194,6458161865649291)]),((15,6636,4,0),[(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,15866444497444496),(-10878787173485114,0),(1060988984981377,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((15,6636,6,0),[(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16464498748953266),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((15,6636,8,0),[(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16464438220574274),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((15,7404,0,0),[(56593902016227524,61310060517579817),(106113566280426603,113187804032455044),(0,14148475504056880),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(0,3349582847334273),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L6198S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6198S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6198S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L6198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6198S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L6198S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6198S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6198S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L6281S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6281S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6281S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L6281S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6281S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6281S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L6636S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S0O0.localLedger at h
  simp at h
theorem linksP15L6636S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S1O0.localLedger at h
  simp at h
theorem linksP15L6636S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S2O0.localLedger at h
  simp at h
theorem linksP15L6636S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S3O0.localLedger at h
  simp at h
theorem linksP15L6636S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L6636S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L6636S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S8O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L6636S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S9O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S9O0.localLedger at h
  simp at h
theorem linksP15L6636S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S10O0.localLedger at h
  simp at h
theorem linksP15L6636S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6636S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6636S11O0.localLedger at h
  simp at h
theorem linksP15L7404S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L7404S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L7404S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0014
