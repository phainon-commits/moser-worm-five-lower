import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0001
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,859,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-6103032498616827,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,859,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-6222229450098427,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,859,3,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-6222229450098427,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,859,4,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-6074176314508399,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,859,5,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-5765860604594555,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5230387652931785),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,859,6,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-5397440934917735,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5172436774078662),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,859,7,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-6222229450098427,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((770,892,0,0),[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-12238635570170754,-10878787173485114),(-6079841482551661,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-6119317785085377,-5439393586742557),(0,538180155470774)]),((770,990,1,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7613511711175217,-4305441243766195),(-16318180760227671,-13598483966856393),(-12304774533578391,-8610882487532389),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7655440583994006,-4305441243766195),(-13598483966856393,-10878787173485114),(-11892066104878039,-8610882487532389),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7109587015334133,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7590852480154050,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,5,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7065384725423447,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-5368663293586807),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,6,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7604311397568454,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,7,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7655441304569947,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((770,990,8,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-7655441304569947,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L859S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L859S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L859S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L859S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L859S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L859S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L859S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L859S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L859S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L859S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L859S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L859S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L859S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L859S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L859S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L859S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L859S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L859S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L859S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L859S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L859S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L892S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L892S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L892S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L990S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L990S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L990S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L990S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L990S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L990S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L990S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP770L990S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L990S8O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L990S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0001
