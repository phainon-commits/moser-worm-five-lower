import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0004
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,1763,7,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,-720551440797306),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]),((770,1763,8,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,-1235750988377504),(-13598483966856393,-10878787173485114),(-8389992815312882,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((770,2011,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8268141262066925,-4305441243766195),(-2719696793371279,0),(0,3812527668870047)]),((770,2011,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,3691285002293710)]),((770,2011,4,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,3570040894565492)]),((770,2011,5,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-10878787173485114,-5919132151144809),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]),((770,2011,6,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]),((770,2011,7,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]),((770,2011,8,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]),((770,2927,0,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-2379734694199870),(-8166416835987642,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-5609374636328262,-5439393586742557),(538180155470774,1076360310941548)]),((770,2927,1,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-2379734694199870),(-8285948855281518,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-5609374636328262,-5439393586742557),(0,538180155470774)]),((770,3041,0,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8603642140483458,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(0,1076360310941548)]),((770,3041,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8268907954867489,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,3041,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7875227054448792,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,3041,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6533340274085002,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-5337241859130628),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,3054,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-8610882487532389,-4472306455431704),(-5439393586742557,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L1763S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1763S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1763S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L1763S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1763S8O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1763S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L2011S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2011S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2011S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L2011S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2011S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2011S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L2011S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2011S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2011S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L2011S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2011S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2011S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L2011S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2011S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2011S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L2011S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2011S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2011S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L2011S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2011S8O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2011S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L2927S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2927S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2927S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L2927S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L2927S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L2927S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L3041S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3041S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3041S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L3041S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3041S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3041S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L3041S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3041S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3041S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L3041S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3041S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3041S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP770L3054S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3054S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3054S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0004
