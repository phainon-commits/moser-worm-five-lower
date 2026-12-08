import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0061
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0061
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,17947,16,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17972,3,0),[(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(381516857969153,2152720621883097)]),((270,18033,2,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10533121130277650),(-16318180760227671,-13598483966856393),(6826081455623487,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,18033,4,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10024166814372719),(-21757574346970227,-19037877553598949),(6704479221652901,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,18037,2,0),[(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8947202660793132,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12909034385085706),(-6799241983428197,-5439393586742557),(51603325394321,4305441243766194)]),((270,18037,4,0),[(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8687669942042965,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((270,18042,0,0),[(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12913763524982415),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,18042,4,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19589964464431073,-19037877553598949),(10324781008635788,10723048374915000),(-13598483966856393,-12805091305685994),(8746890475703036,9178612741742177),(-7873060282596072,-5439393586742557),(0,3928400603538677)]),((270,18042,6,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8685233674788543,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L17947S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L17947S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S17O0.localLedger at h
  simp at h
theorem linksP270L17947S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S18O0.localLedger at h
  simp at h
theorem linksP270L17947S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S19O0.localLedger at h
  simp at h
theorem linksP270L17947S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S20O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S20O0.localLedger at h
  simp at h
theorem linksP270L17972S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17972S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17972S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L18033S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18033S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18033S0O0.localLedger at h
  simp at h
theorem linksP270L18033S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18033S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18033S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L18033S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18033S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18033S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L18033S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18033S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18033S6O0.localLedger at h
  simp at h
theorem linksP270L18037S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18037S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18037S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L18037S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18037S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18037S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L18042S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18042S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18042S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L18042S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18042S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18042S2O0.localLedger at h
  simp at h
theorem linksP270L18042S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18042S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18042S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L18042S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18042S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18042S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0061
