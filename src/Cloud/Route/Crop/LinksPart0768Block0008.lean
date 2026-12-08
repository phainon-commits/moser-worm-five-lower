import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0008
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,4797,0,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12827120032759330,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2735119640511186)]),((768,4797,1,0),[(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12769383164960500,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,4836,0,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-12109053498092422,-11839963420357035),(-15897460968222182,-14958332363542032),(-12083067007666553,-10763603109415486),(-5609374636328262,-5439393586742557),(-4305441243766195,-3197077993584580)]),((768,5086,2,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10639489668292678,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-10245411730530832),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]),((768,5109,0,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(2652839157010665,3537118876014220),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8898960101584739),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,5461,0,0),[(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8758334662788140),(-5779355685913967,-5439393586742557),(-2152720621883098,-352845141301462)]),((768,5487,0,0),[(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-9518938776799475,-8159090380113836),(-10763603109415486,-8756062686848124),(-5609374636328262,-5439393586742557),(-2152720621883098,-1418814026606)]),((768,5552,0,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12109053498092422,-11839963420357035),(-18060025378026800,-16318180760227671),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-4305441243766195,-2999769889589926)]),((768,5552,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12694975052205055,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,5836,0,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-3767261088295421),(-19037877553598949,-16318180760227671),(-8487558797640237,-4305441243766195),(-7479166181771017,-6799241983428197),(-1076360310941549,0)]),((768,5836,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4927365293875967),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]),((768,6053,0,0),[(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12426471883573107,-11839963420357035),(-18689124923350871,-16318180760227671),(-12916323731298583,-10763603109415486),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)]),((768,6053,1,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12504006575333857,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]),((768,6156,0,0),[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19437794678493656),(-12109053498092422,-11839963420357035),(-17376528113811618,-16318180760227671),(-12503227632742307,-11124958973148767),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,6156,1,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-20037573988803694),(-11968197835282871,-11839963420357035),(-16950009847213897,-16318180760227671),(-11809578894679061,-11347852567058468),(-5986798555402067,-5439393586742557),(-4158858803670480,-2183252865628847)]),((768,6156,2,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12445250092579391,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L4797S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L4797S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L4797S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L4797S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L4797S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L4797S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L4836S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L4836S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L4836S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L5086S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5086S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5086S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L5109S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5109S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5109S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L5461S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5461S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5461S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L5487S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5487S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5487S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L5552S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5552S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5552S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L5552S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5552S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5552S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L5836S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5836S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5836S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L5836S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L5836S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L5836S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L6053S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6053S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6053S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L6053S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6053S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6053S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L6156S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6156S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6156S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L6156S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6156S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6156S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L6156S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6156S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6156S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0008
