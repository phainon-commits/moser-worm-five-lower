import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0042
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,4963,2,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,13454503886769356),(-10878787173485114,-7563802779928151),(12916323731298582,14927394975973802),(-8159090380113836,-5439393586742557),(532011304845187,4305441243766194)]),((783,4963,6,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-14707266952523276,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-6853309858682599),(12916323731298582,15309388855215487),(-8159090380113836,-5439393586742557),(892638666302745,4305441243766194)]),((783,5029,1,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8635111853527641,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,5029,3,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14145741577736094),(-5439393586742557,-2719696793371279),(39844967199212,2152720621883097)]),((783,5029,4,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8708163842363292,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,5029,5,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-20988601644131314,-19037877553598949),(9747694796416116,10763603109415485),(-16318180760227671,-14347788909690622),(12916323731298582,13944409057114422),(-5439393586742557,-2719696793371279),(1303253101320354,2152720621883097)]),((783,5029,6,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8905610296938500,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,5029,9,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14712600655633964),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,5173,2,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4309438999083418,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,5173,3,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4560211676126394,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,5174,0,0),[(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12812929730765441),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L4963S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4963S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4963S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L4963S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4963S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4963S3O0.localLedger at h
  simp at h
theorem linksP783L4963S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4963S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4963S4O0.localLedger at h
  simp at h
theorem linksP783L4963S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4963S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4963S5O0.localLedger at h
  simp at h
theorem linksP783L4963S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4963S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4963S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L5029S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5029S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5029S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L5029S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5029S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5029S2O0.localLedger at h
  simp at h
theorem linksP783L5029S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5029S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5029S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L5029S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5029S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5029S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L5029S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5029S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5029S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L5029S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5029S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5029S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L5029S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5029S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5029S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L5173S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5173S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5173S0O0.localLedger at h
  simp at h
theorem linksP783L5173S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5173S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5173S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L5173S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5173S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5173S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L5174S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5174S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5174S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0042
