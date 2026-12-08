import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0002
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,1229,15,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(1183499144636841,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1229,16,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(258970669516670,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),((525,1263,0,0),[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(8842797190035550,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12168817706299509),(-10878787173485114,-5439393586742557),(-538180155470775,0)]),((525,1263,1,0),[(9432317002704587,14148475504056880),(311266461089251372,318340698841279812),(8842797190035550,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11267978885795247),(-10878787173485114,-5439393586742557),(-538180155470775,0)]),((525,1263,3,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12398850766626488),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1287,0,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(5915737517889683,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1287,1,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(5195885756330484,8319659559500282),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1287,6,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(3120439698293661,4305441243766194),(-14856931295915993,-10878787173485114),(6652166128957306,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1410,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,10639989747995301),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1410,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(8610882487532388,10141861365018629),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1410,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,9641522255056872),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1410,6,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,11487992337671252),(-10878787173485114,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L1229S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S15O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L1229S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S16O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L1263S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1263S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1263S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L1263S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1263S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1263S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L1263S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1263S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1263S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L1287S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1287S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1287S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L1287S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1287S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1287S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L1287S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1287S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1287S4O0.localLedger at h
  simp at h
theorem linksP525L1287S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1287S6O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1287S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L1410S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L1410S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L1410S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP525L1410S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S3O0.localLedger at h
  simp at h
theorem linksP525L1410S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S4O0.localLedger at h
  simp at h
theorem linksP525L1410S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S5O0.localLedger at h
  simp at h
theorem linksP525L1410S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S6O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0002
