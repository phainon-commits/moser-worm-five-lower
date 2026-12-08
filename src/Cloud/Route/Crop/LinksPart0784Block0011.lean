import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0011
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,7419,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-7593075456930120,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4416048930038473),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((784,7426,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(2652839157010665,3537118876014220),(-13598483966856393,-10878787173485114),(-8486090263873744,-4305441243766195),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,0)]),((784,7426,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8098566684865588,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,7426,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-6619338130265508,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4914436720353682),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,7705,2,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-3995183581693029,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]),((784,7770,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-7689649926763513,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4713174095598226),(2719696793371278,4079545190056917),(-4305441243766195,0)]),((784,8096,0,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-13185413809033971,-12916323731298583),(-6799241983428197,-5439393586742557),(-12532559396971386,-10763603109415486),(0,679924198342819),(-4305441243766195,-2152720621883098)]),((784,9800,0,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(-14958332363542032,-13598483966856393),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-7628209298631133,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((784,10005,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12400424504480276,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((784,10049,0,0),[(74279496396298625,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(-11451673869124256,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9035195071176607),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]),((784,10098,0,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12833334279669161,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,0)]),((784,10098,1,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10810948551578106,-8819965522968780),(-10878787173485114,-7198170297988719),(-14880121591405220,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,-656675986562385)]),((784,10098,2,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4637966143548960),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((784,10137,1,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8786865146571517),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((784,10242,0,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-12449410698059141,-8610882487532389),(-10878787173485114,-5439393586742557),(-12443294449477201,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L7419S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7419S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7419S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L7426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7426S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7426S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L7426S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7426S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7426S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L7426S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7426S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7426S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L7705S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7705S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7705S0O0.localLedger at h
  simp at h
theorem linksP784L7705S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7705S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7705S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L7770S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L7770S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L7770S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L8096S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L8096S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L8096S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L9800S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L9800S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L9800S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L10005S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10005S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10005S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L10049S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10049S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10049S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L10098S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10098S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10098S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L10098S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10098S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10098S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L10098S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10098S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10098S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L10137S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10137S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10137S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L10242S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10242S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10242S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0011
