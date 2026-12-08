import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0011
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,4428,0,0),[(9432317002704587,14148475504056880),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(8610882487532388,11740563572261415),(-8159090380113836,-5439393586742557),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,4477,5,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16245032934791949),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4477,6,0),[(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16826609776272065),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4477,7,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16693343579554560),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4477,11,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16052476308548155),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((15,4477,12,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10111700938458113),(-16318180760227671,-10878787173485114),(9617246051625493,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((15,4477,13,0),[(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16158441324036571),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((15,4477,14,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16693109392373936),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((15,4477,20,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21669226692648145,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15622978460436967),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4511,0,0),[(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-19037877553598949,-16454035986298958),(12916323731298582,13219497411301880),(-19037877553598949,-16318180760227671),(14691890582531522,17221764975064777),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L4428S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4428S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4428S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L4477S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S0O0.localLedger at h
  simp at h
theorem linksP15L4477S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S1O0.localLedger at h
  simp at h
theorem linksP15L4477S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S2O0.localLedger at h
  simp at h
theorem linksP15L4477S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S3O0.localLedger at h
  simp at h
theorem linksP15L4477S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S4O0.localLedger at h
  simp at h
theorem linksP15L4477S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L4477S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L4477S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L4477S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S10O0.localLedger at h
  simp at h
theorem linksP15L4477S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L4477S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S12O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L4477S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S13O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L4477S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S14O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L4477S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4477S20O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4477S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L4511S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4511S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4511S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0011
