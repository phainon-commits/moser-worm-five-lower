import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0004
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,1615,1,0),[(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-19404540819421093),(4305441243766194,4843621399236968),(-18786744948873754,-16318180760227671),(7424025459013379,8610882487532388),(-10878787173485114,-8159090380113836),(-3530644846177136,-2152720621883098)]),((525,1615,2,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(5150626381515262,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]),((525,1624,0,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-18275319057493321),(5381801554707742,5919981710178516),(-19800745897358939,-16318180760227671),(8610882487532388,10442012949527975),(-10878787173485114,-8159090380113836),(-3477356093658267,-2152720621883098)]),((525,1624,1,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-18489452609695831),(4843621399236968,5381801554707742),(-19585973194297312,-16318180760227671),(8610882487532388,9933279129860800),(-10878787173485114,-8159090380113836),(-3647368781031354,-2152720621883098)]),((525,1624,2,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-18686732611228810),(4305441243766194,4843621399236968),(-19388495754956669,-16318180760227671),(8610882487532388,9422336024360422),(-10878787173485114,-8159090380113836),(-3743927398194059,-2152720621883098)]),((525,1624,3,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12203751948465037),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]),((525,1624,4,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11645393504935821),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]),((525,1636,0,0),[(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(17685594380071100,21222713256085320),(-21757574346970227,-19037877553598949),(4305441243766194,4843621399236968),(-19324743519207552,-16318180760227671),(7055054548742169,8610882487532388),(-8159090380113836,-5439393586742557),(-3146466180684221,-2152720621883098)]),((525,1636,1,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(17685594380071100,21222713256085320),(-21757574346970227,-17313191650380099),(4305441243766194,5381801554707742),(-20858919592141255,-16318180760227671),(5843555984790009,8604058633376997),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]),((525,1666,0,0),[(0,9432317002704587),(320993537998290477,321877817717294032),(14148475504056880,15032755223060435),(-21757574346970227,-19037877553598949),(4305441243766194,6069122194862578),(-21757574346970227,-19037877553598949),(9184035796269470,10763603109415485),(-8159090380113836,-5439393586742557),(-2048932466310568,0)]),((525,1666,1,0),[(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12802313485435833),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1666,2,0),[(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(4305441243766194,5712829097686402),(-21757574346970227,-19037877553598949),(9998046657109910,12567219820279570),(-8159090380113836,-5439393586742557),(-1162738631218575,0)]),((525,1666,3,0),[(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(9144608763115678,12800509163281123),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1666,4,0),[(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,12475254874736784),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1666,5,0),[(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12702290339151785),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1666,6,0),[(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12488035009615351),(-8159090380113836,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L1615S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1615S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1615S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L1615S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1615S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1615S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L1624S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1624S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1624S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L1624S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1624S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1624S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L1624S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1624S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1624S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L1624S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1624S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1624S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L1624S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1624S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1624S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L1636S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1636S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1636S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L1636S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1636S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1636S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L1666S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L1666S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP525L1666S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP525L1666S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP525L1666S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP525L1666S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP525L1666S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S6O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0004
