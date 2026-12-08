import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0002
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,553,3,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-5012628162597286),(-16318180760227671,-10878787173485114),(-12455431110041010,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((2,553,4,0),[(61310060517579817,66026219018932111),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-7862201923750496,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4369586193402817),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((2,553,5,0),[(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-8289695850171490,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((2,553,6,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-7201571416427310,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5064371279724041),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((2,563,1,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11771219755068911,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,563,2,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-11609744451437437,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((2,563,3,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11771219755068911,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((2,563,4,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-11438111909350378,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,563,5,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-11438111909350378,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((2,563,6,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-5408922591951738),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,563,7,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5428996396498824),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,650,0,0),[(66026219018932111,70742377520284405),(28296951008113761,30065510446120871),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12886450093962339,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((2,650,3,0),[(66026219018932111,70742377520284405),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6364427906172874,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6146069617231919),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,650,4,0),[(66026219018932111,70742377520284405),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6067074318040021,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6474157210373830),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,658,1,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-7795702852516654,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L553S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L553S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L553S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L553S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L553S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L553S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L553S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L553S5O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L553S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L553S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L553S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L553S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L563S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L563S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L563S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L563S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L563S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L563S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L563S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L563S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L563S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L563S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L563S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L563S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L563S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L563S5O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L563S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L563S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L563S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L563S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP2L563S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L563S7O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L563S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP2L650S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L650S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L650S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP2L650S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L650S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L650S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP2L650S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L650S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L650S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP2L650S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L650S5O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L650S5O0.localLedger at h
  simp at h
theorem linksP2L658S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L658S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L658S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0002
