import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0036
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,4007,1,0),[(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(12916323731298582,13841521621467366),(-13598483966856393,-10878787173485114),(12916323731298582,14946074466076254),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,4227,0,0),[(11790396253380733,14148475504056880),(442139859501777517,445676978377791737),(12379916066049770,13264195785053325),(-21757574346970227,-20397725950284588),(9687242798473936,10011656174895854),(-17678029156913310,-16318180760227671),(10776688047916832,12118788839334916),(-8159090380113836,-6799241983428197),(538180155470774,1076360310941548)]),((783,4386,0,0),[(9432317002704587,14148475504056880),(435065621749749076,438602740625763297),(10611356628042660,11495636347046215),(-21757574346970227,-16318180760227671),(8610882487532388,12145229652891193),(-16318180760227671,-10878787173485114),(12916323731298582,14435051376646494),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((783,4386,1,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12388100494171970),(-16318180760227671,-10878787173485114),(12916323731298582,14620501682966267),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((783,4643,0,0),[(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(8842797190035550,10611356628042660),(-9518938776799475,-8159090380113836),(8919512368556237,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13453045441066030),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((783,4770,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-21453675767570908,-16318180760227671),(5564460349834486,8610882487532388),(-8159090380113836,-5439393586742557),(0,4240934565007501)]),((783,4770,1,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(3229080932824645,3767261088295419),(-21488789433145590,-16318180760227671),(5199147803612581,8610882487532388),(-8159090380113836,-5439393586742557),(0,4089679189938427)]),((783,4770,2,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(5497894985614129,7566429279230835),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4770,3,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(3229080932824645,3712126940793240),(-21757574346970227,-16318180760227671),(5174405387547778,6449977564118464),(-8159090380113836,-5439393586742557),(0,3398620201804904)]),((783,4781,1,0),[(14148475504056880,16506554754733027),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(4801292606771268,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,9520853887505018),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((783,4787,0,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,10209233053716270),(-7479166181771017,-6799241983428197),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L4007S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4007S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4007S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L4227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4227S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L4386S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4386S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4386S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L4386S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4386S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4386S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L4523S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4523S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4523S0O0.localLedger at h
  simp at h
theorem linksP783L4643S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4643S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4643S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L4770S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4770S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4770S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L4770S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4770S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4770S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L4770S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4770S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4770S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L4770S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4770S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4770S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L4770S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4770S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4770S4O0.localLedger at h
  simp at h
theorem linksP783L4781S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4781S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4781S0O0.localLedger at h
  simp at h
theorem linksP783L4781S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4781S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4781S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L4787S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4787S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4787S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L4796S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S0O0.localLedger at h
  simp at h
theorem linksP783L4796S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0036
