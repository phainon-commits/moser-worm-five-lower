import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0003
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,1410,7,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10871296066008931),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1410,8,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11810776491891972),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1410,9,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10636152681112782),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1410,10,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11444016308605845),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1410,15,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12181187112892060),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1410,17,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12225723750039082),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1420,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(9290726431729848,12633849315758621),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1420,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8898768428384598,12134810845369249),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1420,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,11634342752314165),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1420,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,11136181222844235),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1420,5,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12848038352308541),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1420,7,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12639344427879953),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1420,13,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12471464645290389),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1420,15,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12360755357810516),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1615,0,0),[(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-18069939061814538),(4305441243766194,4843621399236968),(-20024455903809090,-16318180760227671),(6845764708010888,8610882487532388),(-8159090380113836,-5439393586742557),(-3600089631855249,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L1410S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S7O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L1410S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S8O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L1410S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S9O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L1410S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S10O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L1410S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S15O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L1410S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S16O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S16O0.localLedger at h
  simp at h
theorem linksP525L1410S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1410S17O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1410S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L1420S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L1420S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L1420S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L1420S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L1420S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP525L1420S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S7O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP525L1420S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S13O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP525L1420S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1420S15O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1420S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP525L1615S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1615S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1615S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0003
