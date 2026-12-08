import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0009
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,4229,0,0),[(14148475504056880,16506554754733027),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12378143575827807),(-19037877553598949,-16318180760227671),(10751234423398875,12916323731298582),(-5439393586742557,-2719696793371279),(1883630544147709,2152720621883097)]),((15,4231,2,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12168816265147628),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,7,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,16779525903175802),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,11,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12190358603461207),(-16138515237557262,-10878787173485114),(11323233369479470,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,16,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(10298786952162546,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,17,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(10161370958604397,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,18,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9060345333223665,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,19,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8992412315868468,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,21,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16990338320869104),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,4231,22,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-20804258142455963,-16318180760227671),(10905841197166653,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15361359674339402),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L4229S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4229S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4229S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L4231S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S0O0.localLedger at h
  simp at h
theorem linksP15L4231S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L4231S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S3O0.localLedger at h
  simp at h
theorem linksP15L4231S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S4O0.localLedger at h
  simp at h
theorem linksP15L4231S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L4231S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S8O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S8O0.localLedger at h
  simp at h
theorem linksP15L4231S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S9O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S9O0.localLedger at h
  simp at h
theorem linksP15L4231S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S10O0.localLedger at h
  simp at h
theorem linksP15L4231S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L4231S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S16O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L4231S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S17O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L4231S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S18O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L4231S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S19O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L4231S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S21O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L4231S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4231S22O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4231S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0009
