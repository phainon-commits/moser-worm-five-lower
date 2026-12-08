import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0064
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0064
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,6060,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,3585388441519631),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6060,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,3588031514068942),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6060,6,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-16318180760227671,-13598483966856393),(571740259317998,2152720621883097),(-16318180760227671,-10878787173485114),(0,2319156370288142),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6060,7,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(119489505313393,2152720621883097),(-16318180760227671,-10878787173485114),(0,2335257639675917),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6060,8,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,3526988643855652),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6060,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,3588434316019614),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6091,4,0),[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4051191067234949)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L6060S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L6060S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L6060S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L6060S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L6060S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L6060S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L6091S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6091S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6091S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0064
