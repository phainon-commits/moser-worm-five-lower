import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0005
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,1666,9,0),[(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12704812354943113),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1666,12,0),[(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,5612315239186955),(-19037877553598949,-16318180760227671),(10357766813458531,12704616358287330),(-8159090380113836,-5439393586742557),(-1070564718653079,0)]),((525,1666,13,0),[(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(9466073542789563,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1666,15,0),[(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12687561766930433),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1785,0,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-17588597215944940),(4843621399236968,5381801554707742),(-20486887675275314,-16318180760227671),(8610882487532388,10945584563158273),(-8159090380113836,-5439393586742557),(-2152720621883098,-417412348439147)]),((525,1785,1,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-17712904491995710),(4305441243766194,4843621399236968),(-20243163672081128,-16318180760227671),(8610882487532388,9499632205484907),(-8159090380113836,-5439393586742557),(-2152720621883098,-621565203291464)]),((525,1785,2,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-18288973971563508),(4843621399236968,5381801554707742),(-19786456876461218,-16318180760227671),(8610882487532388,10065621548222739),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((525,1785,3,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-18473832685036229),(4305441243766194,4843621399236968),(-19601405048636475,-16318180760227671),(8610882487532388,9551296059258221),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((525,1785,4,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11467389630383928),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1785,5,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12390998650604175),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1785,6,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11063082396572459),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1785,7,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11796360649628744),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1785,8,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12330345611974630),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1797,0,0),[(0,2358079250676146),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(9798445680472969,12916323731298582),(-10878787173485114,-5439393586742557),(-538180155470775,0)]),((525,1797,1,0),[(0,2358079250676146),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-18878850406724913),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(10877296301864468,12075841792712370),(-10071386155745773,-5439393586742557),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L1666S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S9O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L1666S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S12O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L1666S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S13O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L1666S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S14O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S14O0.localLedger at h
  simp at h
theorem linksP525L1666S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1666S15O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1666S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L1785S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L1785S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L1785S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L1785S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L1785S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L1785S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L1785S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S6O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP525L1785S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S7O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP525L1785S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1785S8O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1785S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP525L1797S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1797S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1797S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP525L1797S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1797S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1797S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0005
