import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0298
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0298
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,37444,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-9518938776799475,-8159090380113836),(-8385310512852298,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,37504,0,0),[(66026219018932111,70742377520284405),(382008838609535774,385545957485549994),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-17221764975064777,-13124575222099776),(-2719696793371279,0),(-2152720621883098,0)]),((768,37517,0,0),[(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-13855335062244437,-12916323731298583),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,37517,7,0),[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-9671559463131582,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,37517,8,0),[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-9459465861416286,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L37444S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L37444S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L37444S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L37504S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L37504S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L37504S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L37517S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L37517S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L37517S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L37517S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L37517S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L37517S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L37517S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L37517S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L37517S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0298
