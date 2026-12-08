import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0005
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,2791,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16999883069775367),(-11089955555692963,-10763603109415486),(-18689532769333125,-16318180760227671),(-12916323731298583,-9425656438293689),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,2791,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-11127620780672529,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,2791,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-11127620780672529,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,2960,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11332399095441095,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2960,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10892042888484331,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9568909817544851),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2960,2,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11923893944164592,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2960,3,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10696585944080511,-8610882487532389),(-21757574346970227,-16318180760227671),(-17016831015893089,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2960,4,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2960,5,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11923893944164592,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2960,6,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11910615891311223,-8610882487532389),(-10878787173485114,-5439393586742557),(-16896559685684383,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2960,7,0),[(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11481203071160999,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2993,5,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6570666828372589,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4929646637303208),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,2993,7,0),[(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-16767183157893045,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,3097,1,0),[(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-764718422486914),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((768,3097,2,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7929169369345585,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-3393924928977392),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((768,3097,5,0),[(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-892883662122474),(-10878787173485114,-8159090380113836),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L2791S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2791S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2791S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L2791S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2791S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2791S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L2791S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2791S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2791S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L2960S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L2960S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L2960S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L2960S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L2960S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L2960S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L2960S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L2960S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2960S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2960S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L2993S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2993S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2993S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L2993S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2993S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2993S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L3097S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L3097S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L3097S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L3097S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L3097S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L3097S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L3097S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L3097S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L3097S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0005
