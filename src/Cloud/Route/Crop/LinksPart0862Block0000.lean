import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0862Block0000
import Cloud.Route.Crop.Target0862
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0862Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((862,205,0,0),[(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4036351166030806,4305441243766194),(-2719696793371279,0),(5041353201884565,8610882487532388),(0,1359848396685639),(0,2152720621883097)]),((862,298,0,0),[(9432317002704587,10611356628042660),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6833815397191579),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(0,679924198342819),(0,2152720621883097)]),((862,324,0,0),[(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4036351166030806,4305441243766194),(-2719696793371279,0),(4563159552298485,8610882487532388),(0,1359848396685639),(0,2152720621883097)]),((862,408,4,0),[(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12797152720550837),(0,1359848396685639),(0,4305441243766194)]),((862,413,4,0),[(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12686009646354856),(0,1359848396685639),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0862.rows batchQueries = true := by native_decide
theorem linksP862L205S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L205S0O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L205S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP862L298S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L298S0O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L298S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP862L324S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L324S0O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L324S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP862L408S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L408S4O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L408S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP862L413S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P862L413S4O0.localLedger k = some b → Target0862.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P862L413S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0862Block0000
