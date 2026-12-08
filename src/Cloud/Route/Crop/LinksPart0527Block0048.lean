import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0048
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0048
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4239,20,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,11712827163164336),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4246,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(5919981710178516,6458161865649291),(-19655950485595365,-16318180760227671),(8861459167919580,11773716550702325),(-7798652169840627,-5439393586742557),(770661012267221,4305441243766194)]),((527,4246,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(5381801554707742,5919981710178516),(-19629715036182096,-16318180760227671),(8610882487532388,11214218876611370),(-7736123472038274,-5439393586742557),(688321520136022,4305441243766194)]),((527,4246,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,11784462499701201),(-8159090380113836,-5439393586742557),(6542829538643,4305441243766194)]),((527,4246,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(8610882487532388,11306940426891555),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4246,4,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,10822084332160728),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4246,8,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12745725215685968),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4246,9,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12745720171654385),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4246,16,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12852915210273028),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4246,17,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12768079643084354),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4246,18,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12768073157900890),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4258,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4843621399236968,5381801554707742),(-10878787173485114,-5439393586742557),(8610882487532388,11216235768668492),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4258,1,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11567124546291824),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4280,0,0),[(14148475504056880,15327515129394953),(318340698841279812,325414936593308252),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9316768766791095,12916323731298582),(-7479166181771017,-6799241983428197),(0,2152720621883097)]),((527,4280,1,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19868048410766304,-16318180760227671),(10025589231279027,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((527,4280,2,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12576616851118056),(-8159090380113836,-6799241983428197),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4239S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4246S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4246S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4246S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4246S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4246S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4246S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4246S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4246S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4246S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4246S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4246S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4258S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4258S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4258S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4258S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4258S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4258S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4280S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4280S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4280S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4280S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4280S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4280S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L4280S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4280S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4280S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0048
