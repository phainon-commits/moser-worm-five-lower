import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0052
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0052
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4389,3,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,14603112023797094),(-19037877553598949,-16318180760227671),(15069044353181679,16416547302424786),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,4,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,14161781598168937),(-19037877553598949,-16318180760227671),(15069044353181679,16416547302424786),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,6,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13707643655776479),(-16318180760227671,-13598483966856393),(15069044353181679,15736239307321722),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,8,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,16750046420878945),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,10,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,16837937950630768),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,12,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,13737456764733731),(-16318180760227671,-13598483966856393),(15069044353181679,15784117975680223),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,13,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,13825624995646659),(-13598483966856393,-10878787173485114),(15069044353181679,15856544504599625),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,15,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,13811596823239355),(-13598483966856393,-10878787173485114),(15069044353181679,15856544504599625),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4389,18,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-11276388007019472),(12916323731298582,14287465894841772),(-15773267543169992,-13598483966856393),(15069044353181679,17221764975064777),(-8048534935597234,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4389S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S0O0.localLedger at h
  simp at h
theorem linksP527L4389S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S1O0.localLedger at h
  simp at h
theorem linksP527L4389S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S2O0.localLedger at h
  simp at h
theorem linksP527L4389S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4389S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4389S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S5O0.localLedger at h
  simp at h
theorem linksP527L4389S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4389S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S7O0.localLedger at h
  simp at h
theorem linksP527L4389S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4389S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4389S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S11O0.localLedger at h
  simp at h
theorem linksP527L4389S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4389S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4389S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S14O0.localLedger at h
  simp at h
theorem linksP527L4389S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4389S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4389S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4389S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0052
