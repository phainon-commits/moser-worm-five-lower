import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0053
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0053
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4397,4,0),[(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(12916323731298582,14522329696273054),(-13598483966856393,-10878787173485114),(15069044353181679,16848743707432695),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4398,2,0),[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13044857185239677,-10878787173485114),(12916323731298582,14519981339283358),(-8159090380113836,-6546369728238939),(15069044353181679,16478098899251984),(-7391064153772610,-5439393586742557),(2152720621883097,4305441243766194)]),((527,4407,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13992684042240130,14530864197710904),(-18841884860983457,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4407,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13992684042240130,14530864197710904),(-21031143006499426,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4407,4,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13454503886769356,13963489908015665),(-21757574346970227,-16318180760227671),(13716918188705100,17066882941287774),(-8159090380113836,-5439393586742557),(1885595915025094,4305441243766194)]),((527,4407,5,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13454503886769356),(-21757574346970227,-16318180760227671),(13284375186669868,16595410103497612),(-8159090380113836,-5439393586742557),(1712064655335135,4305441243766194)]),((527,4407,13,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13245580098615788),(12916323731298582,14465895629774429),(-18673891227395312,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(1583686845797162,4305441243766194)]),((527,4411,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13992684042240130,14530864197710904),(-10878787173485114,-7137210294008572),(12916323731298582,16304551786891337),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4411,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13454503886769356,13992684042240130),(-10878787173485114,-5981320016527362),(13411314006054903,16430396771998876),(-8159090380113836,-5439393586742557),(1541234834845657,4305441243766194)]),((527,4411,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,13454503886769356),(-10878787173485114,-5620027563476834),(13073562048400625,16164956771689480),(-8159090380113836,-5439393586742557),(1409494097393935,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4397S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4397S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4397S1O0.localLedger at h
  simp at h
theorem linksP527L4397S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4397S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4397S3O0.localLedger at h
  simp at h
theorem linksP527L4397S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4397S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4397S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4398S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4398S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4398S0O0.localLedger at h
  simp at h
theorem linksP527L4398S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4398S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4398S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4407S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4407S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S1O0.localLedger at h
  simp at h
theorem linksP527L4407S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S2O0.localLedger at h
  simp at h
theorem linksP527L4407S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4407S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4407S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4407S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4407S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4407S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4407S14O0.localLedger at h
  simp at h
theorem linksP527L4411S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4411S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4411S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4411S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4411S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4411S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4411S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4411S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4411S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0053
