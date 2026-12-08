import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0894Block0002
import Cloud.Route.Crop.Target0894
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0894Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((894,2584,1,0),[(9432317002704587,10611356628042660),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,14305762038543942),(2719696793371278,4079545190056917),(3229080932824645,3498171010560032)]),((894,2596,0,0),[(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10960882390372525),(8159090380113834,10878787173485113),(9160102586985713,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]),((894,2596,1,0),[(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10997191491432297),(5439393586742556,8159090380113834),(9120174032977416,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]),((894,2596,2,0),[(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10888548815749432),(5439393586742556,10878787173485113),(8997152984980224,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]),((894,2596,3,0),[(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,16291970530972314),(2719696793371278,5439393586742556),(0,2152720621883097)]),((894,2596,4,0),[(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12193294950418253),(5439393586742556,10878787173485113),(12916323731298582,14536243297105837),(2719696793371278,5439393586742556),(0,2152720621883097)]),((894,2596,5,0),[(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12690656640594362),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]),((894,2625,0,0),[(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9795961134630542),(8159090380113834,10878787173485113),(10908687472131151,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]),((894,2625,1,0),[(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9850271663832869),(5439393586742556,8159090380113834),(10507219307524776,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]),((894,2625,3,0),[(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,16358627408337100),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]),((894,2625,5,0),[(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11774361466168965),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]),((894,3196,0,0),[(4716158501352293,7074237752028440),(374934600857507334,382008838609535774),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,11979747947031211),(10878787173485113,13598483966856391),(12916323731298582,16435368745987493),(5439393586742556,6119317785085375),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0894.rows batchQueries = true := by native_decide
theorem linksP894L2584S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2584S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2584S0O0.localLedger at h
  simp at h
theorem linksP894L2584S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2584S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2584S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP894L2584S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2584S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2584S2O0.localLedger at h
  simp at h
theorem linksP894L2596S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2596S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2596S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP894L2596S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2596S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2596S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP894L2596S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2596S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2596S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP894L2596S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2596S3O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2596S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP894L2596S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2596S4O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2596S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP894L2596S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2596S5O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2596S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP894L2625S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2625S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2625S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP894L2625S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2625S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2625S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP894L2625S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2625S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2625S2O0.localLedger at h
  simp at h
theorem linksP894L2625S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2625S3O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2625S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP894L2625S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2625S4O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2625S4O0.localLedger at h
  simp at h
theorem linksP894L2625S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L2625S5O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L2625S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP894L3196S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3196S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3196S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0894Block0002
