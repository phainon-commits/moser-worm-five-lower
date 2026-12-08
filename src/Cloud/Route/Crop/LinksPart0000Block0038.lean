import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0038
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11708,1,0),[(68384298269608258,70742377520284405),(33602629322135091,34486909041138646),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-21757574346970227,-19037877553598949),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,-297579848978132)]),((0,11712,0,0),[(68384298269608258,70742377520284405),(33602629322135091,34486909041138646),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-8610882487532389,-8341792409797002),(-16318180760227671,-14958332363542032),(-12916323731298583,-11420834660027903),(-5439393586742557,-2719696793371279),(-2152720621883098,-364908303119351)]),((0,11712,2,0),[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9725128519691258),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11712,3,0),[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9725130681419079),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11712,4,0),[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-12538114316895770,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11712,5,0),[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-12545107506397151,-11221650176284501),(-2719696793371279,0),(-2152720621883098,-1011006955452909)]),((0,11713,0,0),[(69563337894946331,70742377520284405),(33602629322135091,34486909041138646),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-12916323731298583,-11701875850022450),(-5439393586742557,-2719696793371279),(-2152720621883098,-631380168175370)]),((0,11713,2,0),[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-8132229831072287,-7534522176590841),(-14744138102816544,-13598483966856393),(-10763603109415486,-10314707356989286),(-5314261971815993,-2719696793371279),(-2037692922792532,-445342592464188)]),((0,11722,1,0),[(68384298269608258,70742377520284405),(31834069884127981,33602629322135091),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-10763603109415486,-8910753047424986),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11737,2,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8998594136860982),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11737,5,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8998594136860982),(-2719696793371279,0),(-2152720621883098,0)]),((0,11737,7,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8452837125377121,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9352542479927165),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11737,9,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8998594136860982),(-2719696793371279,0),(-2152720621883098,0)]),((0,11738,0,0),[(73100456770960552,75458536021636699),(34929048900640423,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-14803172007308057,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11738,1,0),[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-13924474323723829,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-742281849431324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11708S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11708S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11708S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11712S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11712S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11712S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11712S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11712S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11712S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11712S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11712S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11712S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11712S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11712S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11712S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11712S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11712S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11712S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11713S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11713S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11713S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11713S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11713S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11713S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11722S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11722S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11722S0O0.localLedger at h
  simp at h
theorem linksP0L11722S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11722S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11722S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11737S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11737S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11737S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11737S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11737S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11737S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11737S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11737S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11737S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11737S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11737S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11737S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11738S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L11738S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11738S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11738S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0038
