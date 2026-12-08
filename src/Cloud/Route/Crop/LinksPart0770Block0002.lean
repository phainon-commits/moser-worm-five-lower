import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0002
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,990,9,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7564546414298624,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,10,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-6212645069515443,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5282436294257261),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,992,0,0),[(70742377520284405,71921417145622478),(353711887601422013,360786125353450453),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-7651408961607584,-4305441243766195),(-13598483966856393,-10878787173485114),(-12305548432138358,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((770,992,1,0),[(70742377520284405,71921417145622478),(353711887601422013,360786125353450453),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-7571983478579278,-4305441243766195),(-16318180760227671,-13598483966856393),(-12175054291063492,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((770,992,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-7594717649498245,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,992,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-7595859762363746,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4805675870216595),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,992,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-7734115947468378,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,992,5,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-7643143234995494,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,992,6,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-6290078880644540,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5204410169705171),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,1167,0,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7980815208720389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5753079749140047),(-7479166181771017,-6799241983428197),(0,1076360310941548)]),((770,1167,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7354775228839169,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5703765693508310),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((770,1167,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8189162536121654,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4334958196011950),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((770,1274,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-3735706347290271,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,1274,6,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-2216031865156702,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-1173043587741938),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,1729,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7532037630748413,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((770,1729,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-7916245839854883,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L990S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S9O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L990S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S10O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L992S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L992S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L992S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L992S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L992S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L992S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L992S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L992S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L992S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L992S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L992S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L992S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L992S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L992S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L992S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L992S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L992S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L992S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L992S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L992S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L992S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L1167S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1167S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1167S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L1167S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1167S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1167S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L1167S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1167S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1167S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L1274S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1274S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1274S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L1274S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1274S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1274S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L1729S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1729S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1729S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP770L1729S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1729S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1729S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0002
