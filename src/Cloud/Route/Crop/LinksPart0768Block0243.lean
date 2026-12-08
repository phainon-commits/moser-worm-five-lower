import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0243
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0243
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,32372,6,0),[(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(7074237752028440,14148475504056880),(-15964600631467021,-13598483966856393),(-14202679326817044,-12916323731298583),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-5101901036426816,0),(-4305441243766195,-477170431750741)]),((768,32372,7,0),[(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14585244622779449,-12916323731298583),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-4519608663037903,0),(-4305441243766195,-904198145538309)]),((768,32385,0,0),[(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-8593738544758885,-7295259259043542),(-9518938776799475,-8839014578456656),(-13185413809033971,-12916323731298583),(-1694195092589670,0),(-4305441243766195,-2996455960840122)]),((768,32385,1,0),[(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-8610882487532389,-5458331043031664),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,-1284764563842103)]),((768,32655,0,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12377191695010568,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]),((768,32655,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12511483991867173,-10763603109415486),(-2719696793371279,0),(-12595648702855354,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,32669,0,0),[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-12646201428528603,-10763603109415486),(-2719696793371279,-1359848396685640),(-4574531321501583,-4305441243766195)]),((768,32723,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-12036751989098675,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195)]),((768,32723,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-12171044285955281,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,32723,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-12171044285955281,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,32758,0,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11750225775045961,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-4759469388399738,-4079545190056918),(-5381801554707744,-4305441243766195)]),((768,32758,1,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11929025165436033,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]),((768,33144,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-12500210581279939,-11839963420357035),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]),((768,33296,0,0),[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(-11712719797349219,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-3399620991714099,-2719696793371279),(-5381801554707744,-4305441243766195)]),((768,33392,0,0),[(68384298269608258,70742377520284405),(350174768725407793,353711887601422013),(10611356628042660,11495636347046215),(-8159090380113836,-6799241983428197),(-12223878355055770,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]),((768,33392,1,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(-8159090380113836,-6799241983428197),(-12223878355055770,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L32372S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32372S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32372S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L32372S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32372S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32372S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L32385S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32385S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32385S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L32385S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32385S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32385S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L32655S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32655S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32655S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L32655S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32655S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32655S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L32669S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32669S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32669S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L32723S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32723S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32723S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L32723S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32723S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32723S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L32723S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32723S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32723S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L32758S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32758S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32758S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L32758S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L32758S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L32758S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L33144S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L33144S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L33144S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L33296S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L33296S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L33296S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L33392S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L33392S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L33392S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L33392S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L33392S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L33392S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0243
