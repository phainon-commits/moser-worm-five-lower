import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0000
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,123,0,0),[(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-5105802234568029,0),(-5439393586742557,0),(0,4305441243766194)]),((770,381,0,0),[(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12722454215691419,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((770,381,1,0),[(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12839964298896591,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((770,381,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6200878784984989,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5711018290348227),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((770,382,1,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12719764305705983,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((770,382,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6308060132660765,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5606121888979395),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((770,458,0,0),[(70742377520284405,75458536021636699),(339563412097365133,341331971535372243),(0,3537118876014220),(-22437498545313047,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4359420308035946),(-5439393586742557,-2719696793371279),(0,1076360310941548)]),((770,629,0,0),[(60131020892241743,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(0,2118035698992941)]),((770,629,1,0),[(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12272412026944076,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,629,4,0),[(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-11092453071902318,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2108725857843241)]),((770,629,5,0),[(56593902016227524,61310060517579817),(360786125353450453,367860363105478894),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12089890861821945,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,629,8,0),[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-5022845208855923),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,629,9,0),[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4654806723851564),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,629,10,0),[(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7734670070366529,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6353259699672935),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((770,633,3,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-7950161908216655,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L123S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L123S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L123S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L123S1O0.localLedger at h
  simp at h
theorem linksP770L381S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L381S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L381S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L381S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L381S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L381S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L381S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L381S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L381S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L382S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L382S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L382S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L382S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L382S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L382S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L458S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L458S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L458S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L629S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L629S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L629S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L629S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L629S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L629S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L629S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L629S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L629S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L629S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L629S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L629S8O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L629S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L629S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L629S9O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L629S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L629S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L629S10O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L629S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L633S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L633S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L633S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0000
