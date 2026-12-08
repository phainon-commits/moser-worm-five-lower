import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0007
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,3954,9,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8940453025959599,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,10,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8745578306915606,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,13,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-20804165908735595,-16318180760227671),(9125342003621817,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15144998821905179),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3962,0,0),[(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(13194768686179943,15468563359869329),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3962,1,0),[(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(12916323731298582,14953125301652865),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4004,1,0),[(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((15,4004,2,0),[(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8937998023730727,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((15,4004,4,0),[(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((15,4045,0,0),[(14148475504056880,15327515129394953),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8965237956004885,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((15,4045,1,0),[(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16741074529845283),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4162,4,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11715496897023441),(-21101221899005072,-16318180760227671),(12916323731298582,16891167615922525),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,6,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,16724232508390798),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L3954S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S9O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L3954S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L3954S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S13O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L3962S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3962S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3962S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L3962S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3962S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3962S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L4004S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4004S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4004S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L4004S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4004S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4004S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L4004S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4004S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4004S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L4045S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4045S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4045S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L4045S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4045S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4045S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP15L4162S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S0O0.localLedger at h
  simp at h
theorem linksP15L4162S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S1O0.localLedger at h
  simp at h
theorem linksP15L4162S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S2O0.localLedger at h
  simp at h
theorem linksP15L4162S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP15L4162S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP15L4162S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S7O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0007
