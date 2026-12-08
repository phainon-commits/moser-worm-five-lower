import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0010Block0000
import Cloud.Route.Crop.Target0010
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0010Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((10,198,1,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-21757574346970227,-19037877553598949),(-2144516864801879,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((10,198,2,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2690900777353871,3229080932824645),(-21757574346970227,-19037877553598949),(-2521338449943522,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((10,198,3,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,2690900777353871),(-21757574346970227,-19037877553598949),(-2886003918970966,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((10,198,4,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-3962021235764894,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((10,236,0,0),[(61310060517579817,62489100142917890),(7074237752028440,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-4010118238633330,0),(-5439393586742557,0),(0,4305441243766194)]),((10,236,1,0),[(61310060517579817,62489100142917890),(0,7074237752028440),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-2958931248168931,0),(-5439393586742557,0),(0,4305441243766194)]),((10,236,2,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4275040865417533,0),(-5439393586742557,0),(0,4305441243766194)]),((10,237,2,0),[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4165808038039498),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0010.rows batchQueries = true := by native_decide
theorem linksP10L198S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S0O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S0O0.localLedger at h
  simp at h
theorem linksP10L198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S1O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP10L198S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S2O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP10L198S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S3O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP10L198S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S4O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP10L236S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L236S0O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L236S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP10L236S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L236S1O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L236S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP10L236S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L236S2O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L236S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP10L237S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L237S2O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L237S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0010Block0000
