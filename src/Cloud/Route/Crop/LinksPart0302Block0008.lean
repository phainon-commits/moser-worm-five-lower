import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0008
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,1378,0,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2593703009332051,-1359848396685640),(11839963420357033,12378143575827807),(0,1359848396685639),(11839963420357033,12109053498092420),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((302,1423,1,0),[(0,2358079250676146),(121809531292739705,122030601222490594),(3537118876014220,7074237752028440),(-659902725623404,0),(10763603109415485,10898148148283178),(2719696793371278,3553536102651105),(11089157878126963,11798889150603535),(-1319393281808911,0),(2812770344998338,3229080932824645)]),((302,1423,2,0),[(0,2358079250676146),(121588461362988816,121809531292739705),(3537118876014220,7074237752028440),(-437200084337903,0),(10763603109415485,10898148148283178),(2719696793371278,3320463653007606),(11244271937356768,11757706794458978),(-999232024011172,0),(2919181396993848,3229080932824645)]),((302,1453,0,0),[(0,2358079250676146),(121588461362988816,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(2719696793371278,4079545190056917),(11839963420357033,12891531595493894),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((302,1453,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11564771145270545),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L1378S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1378S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1378S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L1423S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1423S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1423S0O0.localLedger at h
  simp at h
theorem linksP302L1423S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1423S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1423S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L1423S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1423S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1423S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L1453S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1453S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1453S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L1453S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1453S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1453S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0008
