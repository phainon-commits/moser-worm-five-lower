import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0003
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,1729,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8299591519560719,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((770,1729,6,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-8610882487532389,-4440653716098664),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((770,1729,7,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-8610882487532389,-4955039733442174),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((770,1737,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7532037630748413,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((770,1737,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-7916246560430823,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((770,1737,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8299591519560719,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((770,1737,6,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-7610680568305467,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((770,1737,7,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8458203254405125,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((770,1737,8,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-7045000352646058,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]),((770,1737,9,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-7921317253323272,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]),((770,1737,12,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8410336835837610,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]),((770,1737,14,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-7835607627518918,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((770,1737,16,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-8298066060294936,-4313074304702631),(-13598483966856393,-10878787173485114),(-7271808115063899,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]),((770,1737,17,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]),((770,1763,0,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(-7253854244933409,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((770,1763,1,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-19037877553598949,-16318180760227671),(-7887561873396205,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L1729S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1729S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1729S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L1729S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1729S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1729S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L1729S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1729S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1729S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L1737S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L1737S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L1737S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L1737S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L1737S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L1737S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S8O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L1737S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S9O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L1737S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S12O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L1737S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S14O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L1737S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S16O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L1737S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1737S17O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1737S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L1763S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1763S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1763S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP770L1763S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L1763S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L1763S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0003
