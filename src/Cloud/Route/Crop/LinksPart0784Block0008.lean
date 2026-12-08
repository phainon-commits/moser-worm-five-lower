import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0008
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,2233,6,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-17098840484243595,-12916323731298583),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2291,0,0),[(64847179393594037,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-5120050903213088),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,0)]),((784,2291,1,0),[(64847179393594037,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-5118980127365685),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,0)]),((784,2319,0,0),[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(8842797190035550,9727076909039105),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-10763603109415486,-8696412689927587),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]),((784,2319,2,0),[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(8842797190035550,10611356628042660),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-10763603109415486,-8619222433466338),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((784,2594,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8392274879316063,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-1076360310941549,0)]),((784,2594,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8207494708620843,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((784,2594,2,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-6218767082704905,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5062195860960036),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((784,2855,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12434510628763978,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]),((784,2855,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4495661762811277),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]),((784,2855,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-5426766934539290),(-8159090380113836,-5439393586742557),(-12657642012734004,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]),((784,4040,0,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-5419737716240890),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4843621399236970,-4305441243766195)]),((784,4142,0,0),[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-12322745697531450,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5650891632443131,-5381801554707744)]),((784,4142,1,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-12453307572744712,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-6458161865649292,-5381801554707744)]),((784,4142,2,0),[(68384298269608258,70742377520284405),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-11697682818625384,-10763603109415486),(-17942499442150940,-16318180760227671),(-15069044353181680,-12916323731298583),(0,1359848396685639),(-6423188712382983,-5381801554707744)]),((784,4149,0,0),[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12029265925654075,-10763603109415486),(-16273005692797472,-13598483966856393),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5919981710178518,-5381801554707744)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L2233S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2233S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2233S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L2291S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2291S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2291S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L2291S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2291S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2291S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L2319S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2319S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2319S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L2319S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2319S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2319S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L2594S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2594S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2594S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L2594S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2594S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2594S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L2594S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2594S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2594S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L2855S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2855S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2855S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L2855S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2855S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2855S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L2855S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2855S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2855S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L4040S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4040S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4040S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L4142S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4142S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4142S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L4142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4142S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4142S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L4142S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4142S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4142S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L4149S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4149S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4149S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0008
