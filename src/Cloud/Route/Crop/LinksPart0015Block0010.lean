import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0010
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,4231,23,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15932350534679406),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,24,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(10151534376442279,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,26,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(10234497166761907,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,27,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(10234497166761907,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,28,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9002020475457486,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,29,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9002020475457486,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4252,0,0),[(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(11839963420357033,12378143575827807),(-13598483966856393,-10878787173485114),(14032441099174617,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4252,4,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-16171883668204346,-10878787173485114),(10770623680802600,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4252,5,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9412620498956287,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4252,6,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17038613305994814),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4268,2,0),[(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(9889238969536698,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]),((15,4347,1,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12906027421686504),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,4364,1,0),[(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-4759469388399738),(2152720621883097,4251563060128096)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L4231S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S23O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L4231S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S24O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L4231S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S26O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L4231S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S27O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L4231S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S28O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L4231S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S29O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L4252S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4252S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4252S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L4252S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4252S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4252S1O0.localLedger at h
  simp at h
theorem linksP15L4252S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4252S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4252S3O0.localLedger at h
  simp at h
theorem linksP15L4252S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4252S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4252S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L4252S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4252S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4252S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L4252S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4252S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4252S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP15L4252S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4252S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4252S7O0.localLedger at h
  simp at h
theorem linksP15L4268S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4268S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4268S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP15L4347S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4347S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4347S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP15L4364S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4364S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4364S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0010
